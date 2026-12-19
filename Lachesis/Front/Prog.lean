import Front.Table
import Front.Decl
import Front.Loop
import Front.Kernel

/-!
# A program read from its text

The front end end to end, for a kernel (`decodeKernelText`) or a litmus file (`readLitmus`). Declarations, bodies and
statements are read by the declaration reader (`Decl.lean`) and the table (`Table.lean`, with its entries in
`Compute.lean`, `Memory.lean` and `Async.lean`), and loops by the pass over the decoded lines (`Loop.lean`). Variables
are laid out by `Front.Layout`'s `buildLayout` and `Vars.of`, and the code is assembled by `Loop.lean`'s `codeOf`. No
typed copy of PTX's statements is made: a declaration enters the layout's terms (`PTX.VarDecl`), and nothing else does.

* **Registers** are block-scoped (S:26277–26280). A statement reads the declarations of its block and the blocks
  around it, innermost first, a declaration counting from its line. ptxas does the same: an inner block's use before
  its own declaration writes the outer register (`cuobjdump -sass`). A launched special register (`launchedNames`) is
  a register numbered first, in order of use. Declaring the name of a special register the front end reads
  (`launchedNames`, `varying`) as a register, variable or parameter is refused by name (`Decl.of`). ptxas reads a
  register so named as the special register until it is written (`.reg .b32 %clock;` then `add.u32 %r1, %clock, 1`
  adds to `SR_CLOCKLO`; after `mov.u32 %clock, 5`, `mov.u32 %r1, %clock` gives 5), and a variable so named as the
  variable, which neither scope reading gives.
* **Labels** are block-scoped too (inline assembly declares its own in braces). A branch names the label of its
  innermost block declaring that name, and a label's key is its name and its block.
-/

namespace Lachesis.Front

/-! ## Declarations in the layout's terms -/

/-- A variable's or a tensor map's type: the one its spelling names (`PTX.types`); a packed pair is refused. -/
def scalarOf (s : String) : Except String PTX.Ty :=
  match PTX.types.lookup s with
  | none | some (.f _ 2) => throw s!"refused: a variable of type .{s}"
  | some t => pure t

def spaceOfDecl : String → Except String Space
  | "global" => pure .global | "shared" => pure .shared | "local" => pure .local | "param" => pure .param
  | s => throw s!"refused: a .{s} variable"

/-- A variable declaration in the layout's terms, its names given ids from `n` on. -/
def varDeclOf (d : Decl) (n : Nat) : Except String PTX.VarDecl := do
  let link : PTX.Linkage := match d.linkage with
    | some "visible" => .visible | some "extern" => .extern | some "weak" => .weak | _ => .none
  let space ← spaceOfDecl d.space
  pure { linkage := link, space, align := d.align, vec := d.vec,
         ty := ← scalarOf d.ty,
         items := d.items.zipIdx.map fun (i, k) =>
           { varId := n + k, shape := if i.dims.isEmpty then .scalar else .array i.dims,
             init := i.init } }

/-- The variables of declarations `ds`, numbered in order from `n`: their names and their declarations in the layout's
terms. -/
def varsOf (ds : List Decl) (n : Nat := 0) : Except String (Array String × List PTX.VarDecl) :=
  ds.foldlM (fun (names, out) d => do
    let v ← varDeclOf d (n + names.size)
    pure (names ++ (d.items.map (·.name)).toArray, out ++ [v])) (#[], [])

/-- The variables' names in the layout. A name declared again, as in an inner block (S:26277–26280), stands for another
variable, which is named apart by its place among the declarations. -/
def apart (xs : Array String) : Array String :=
  xs.mapIdx fun i x => if (xs.extract 0 i).contains x then s!"{x}@{i}" else x

def regNamesOf (d : Decl) (n : Nat) : List (String × Nat × PTX.Ty) :=
  let t := (PTX.types.lookup d.ty).getD (.b 0)
  let names := d.items.flatMap fun i => match i.range with
    | some c => (List.range c).map fun j => s!"{i.name}{j}"
    | none => [i.name]
  names.zipIdx.map fun (s, j) => (s, n + j, t)

/-! ## Operands' names -/

mutual
/-- The words an operand names, in order; for a nested list (`mem`, `vec`, `paren`), its elements' words in order
(`Opd.wordsList xs = xs.flatMap Opd.words`). It is total by structural recursion over the nested inductive `Opd`. -/
def Opd.words : Opd → List String
  | .word s => [s]
  | .sum a _ => [a]
  | .neg a => a.words
  | .pipe a b => a.words ++ b.words
  | .mem xs | .vec xs | .paren xs => Opd.wordsList xs
  | .sink => []
def Opd.wordsList : List Opd → List String
  | [] => []
  | x :: xs => x.words ++ Opd.wordsList xs
end


/-- A cache-policy descriptor is opaque. Only this literal policy and the
    matching final operand of this copy form are admitted. D-POL assumes
    PTX-valid launches and ignores cache residency and replacement. -/
private def policyReg (s : Stmt) : Option String := do
  guard (s.op == ["createpolicy","fractional","L2::evict_first","b64"])
  let [.word r, .word "1.0"] := s.opds | none
  pure r

private def policyCopy := ["cp","async","bulk","shared::cluster","global",
  "mbarrier::complete_tx::bytes"]

/-- Check uses before erasing descriptor bits. A unique .b64 declaration
    excludes shadowing. No register is available as an untyped policy.
    The self-move keeps both the guard and the dependency on a defined
    descriptor, even if control flow bypasses its only producer. -/
def lowerPolicies (items : List BItem) : Except String (List BItem) := do
  let keys := items.filterMap fun | .stmt s => policyReg s | _ => none
  if keys.isEmpty then return items
  let regs : List (String × Nat × PTX.Ty) := items.flatMap fun
    | .decl d => if d.space == "reg" then regNamesOf d 0 else []
    | _ => []
  for k in keys do
    let [(_,_,PTX.Ty.b 64)] := regs.filter (·.1 == k) |
      throw "refused: cache policy needs a unique .b64 register"
    if keys.count k != 1 then throw "refused: multiple policy producers"
  let leaks := fun (ops : List Opd) => (Opd.wordsList ops).any keys.contains
  let mut out : Array BItem := #[]
  for item in items do
    let .stmt s := item | out := out.push item; continue
    if s.guard.any (fun g => keys.contains g.1) then throw "refused: policy guard"
    if let some k := policyReg s then
      out := out.push (.stmt { s with op := ["mov","b64"], opds := [.word k,.word "0"] })
    else if s.op == policyCopy ++ ["L2::cache_hint"] then
      let [a,b,c,d,.word k] := s.opds | throw "refused: cache policy operand"
      if !keys.contains k || leaks [a,b,c,d] then throw "refused: unvalidated policy use"
      out := out.push (.stmt { s with op := ["mov","b64"], opds := [.word k,.word k] })
      out := out.push (.stmt { s with op := policyCopy, opds := [a,b,c,d] })
    else
      if leaks s.opds then throw "refused: policy bits exposed or overwritten"
      out := out.push item
  return out.toList

/-- The words a body's statements name, in order. -/
def bodyWords (items : List BItem) : List String :=
  items.flatMap fun | .stmt st => (st.guard.map (·.1)).toList ++ Opd.wordsList st.opds | _ => []

/-- The variables the bodies `items` name, found by their words (`texts`: each variable's declared name). Of the
`.shared` variables of `ds`, the layout places only these (`PTX.buildLayout`). Refused by name: a `.shared` variable
whose name another declaration also takes (`others`, the names declared around the bodies; or a body's register, call
argument or label), since a word may then name the other (S:26277–26280), and ptxas places the unnamed variable
elsewhere. -/
def namedOf (texts : Array String) (ds : List PTX.VarDecl) (others : List String) (items : List BItem) :
    Except String (List Nat) := do
  let names := texts.toList ++ others ++ items.flatMap fun
    | .decl d =>
      if d.space == "reg" then (regNamesOf d 0).map (·.1)
      else if d.space == "param" then d.items.map (·.name) else []
    | .label l | .targets l _ => [l]
    | _ => []
  let shared := (ds.filter (·.space == .shared)).flatMap fun d => d.items.map fun i => texts.getD i.varId ""
  if let some x := shared.find? fun x => names.count x > 1 then
    throw s!"refused: the .shared variable {x}, its name declared again (S:26277-26280)"
  let words := bodyWords items
  pure ((List.range texts.size).filter fun k => words.contains (texts.getD k ""))

/-- The fixed special registers the statements name, each once in order of use (PTX spellings, S:2314–2393). -/
def launchedUsedOf (items : List BItem) : List PTX.SReg :=
  ((bodyWords items).filterMap fun name => launched.find? (fun r => r.print == name)).eraseDups

/-- The launched special registers' names and the decoder state for the first register slots, indexed by `used` as in
`threadEnv`. -/
private def launchedSlots (used : List PTX.SReg) : (String → Option Reg) × DState :=
  (fun s => used.findIdx? (fun r => r.print == s), { regs := (List.range used.length).map some })

/-! ## Scopes and bodies -/

/-- A block's declarations, each name with what it stands for. -/
abbrev Frame := List (String × Bind)

/-- The variables `ids` of a layout, each declared name with its variable (`names`: the layout's names; `texts`: the
declared ones). Only variables laid out are included: a `.shared` one no statement names is not (`PTX.buildLayout`). -/
def frameOf (V : Vars) (texts names : Array String) (ids : List Nat) : Frame :=
  ids.filterMap fun k => (V.vars.find? (·.name == names.getD k "")).map fun v => (texts.getD k "", .var v)

/-- Checks a block's names `xs`: one declaration per name (ptxas: "Duplicate definition"). It is checked on a body's
register and variable declarations in each of its blocks, on the module's variables and the selected entry's name
(`checkVarDecls`), and on a litmus file's runner and `local` registers. Open: a second declaration that ptxas rejects is
not refused among an entry's parameters or between them and the body's top level, among a litmus file's `local`
variables or between them and its registers, or between a label and another name of its block. -/
def onceEach {m : Type → Type} [Monad m] [MonadExcept String m] (xs : List String)
    (message : String → String := fun x => s!"{x} declared twice in one block (ptxas: \"Duplicate definition\")") :
    m Unit := do
  if let some x := xs.find? fun x => xs.count x > 1 then throw (message x)

/-- Refuses by name, as not covered: a module variable's name declared more than once, or also the selected entry's
name, since the model reads one declaration per name (PTX lets an `.extern` declaration repeat, S:49837–49840); and an
`.extern` variable outside `.shared`, which external linkage resolves against another module's definition
(S:49837–49840, S:49852). -/
private def checkVarDecls (moduleDecls locals : List Decl) (body : List BItem) (entry : Option String := none) :
    Except String Unit := do
  onceEach (entry.toList ++ moduleDecls.flatMap fun d => d.items.map (·.name)) fun x =>
    s!"not covered: {x} declared more than once in the module, the model reads one declaration per name (S:49837-49840)"
  let bodyDecls := body.filterMap fun | .decl d => some d | _ => none
  if let some d := (moduleDecls ++ locals ++ bodyDecls).find?
      (fun d => d.linkage == some "extern" && d.space != "shared") then
    throw s!"not covered: .extern .{d.space} {", ".intercalate (d.items.map (·.name))}, external linkage (S:49837-49840, S:49852)"

/-- A body read. Each statement is read by the table against the names in scope; labels and `.branchtargets` tables are
keyed by name and block, and each branch goes to the key of the innermost block around it declaring its label. The
blocks around the body are `frames`, innermost first; the first is the body's own, which its top-level declarations
join. A declaration joins its block's frame, one declaration per register or variable name in a block (`onceEach`),
and a statement reads each name as the innermost frame declaring it gives it, a register or a variable alike
(S:26277–26280). `n` is the first id the body's register declarations take, and `vnames` its variables' names in the
layout (`apart`), in order. It gives the body, the numbers its statements name (`Rest.lits`), the next register id and
block number, the names left and its own frame. -/
def readBody (E0 : Names) (V : Vars) (frames0 : List Frame) (n : Nat)
    (vnames : List String) (items : List BItem) (nb0 : Nat := 1) :
    DM (Body × List Nat × Nat × Nat × List String × Frame) := do
  let mut frames := frames0
  let mut blocks : List Nat := [0]
  let mut nb := nb0
  let mut next := n
  let mut vns := vnames
  let mut lits : Array Nat := #[]
  let mut code : Array Stm := #[]
  let mut chains : Array (List Nat) := #[]
  let mut labels : List (String × Nat × Nat) := []
  let mut tables : List (String × List Nat × List String) := []
  for it in items do
    match it with
    | .open => frames := [] :: frames; blocks := nb :: blocks; nb := nb + 1
    | .close => frames := frames.drop 1; blocks := blocks.drop 1
    | .decl d =>
      let bs : Frame ← if d.space == "reg" then do
          if d.vec != 1 then throw "not covered: a vector register (S:4115-4118)"
          let rs := regNamesOf d next
          next := next + rs.length
          pure (rs.map fun (x, id, t) => (x, Bind.reg id t))
        else if d.space == "param" then pure (d.items.map fun i => (i.name, Bind.arg))
        else do
          let here := vns.take d.items.length
          vns := vns.drop d.items.length
          pure ((d.items.zip here).filterMap fun (i, x) => (V.vars.find? (·.name == x)).map fun v => (i.name, .var v))
      onceEach ((bs ++ frames.headD []).map (·.1))
      frames := match frames with | f :: fs => (bs ++ f) :: fs | [] => [bs]
    | .label l => labels := labels ++ [(l, blocks.headD 0, code.size)]
    | .targets l ls => tables := tables ++ [(l, blocks, ls)]
    | .stmt st =>
      let fs := frames
      let (g, o, r) ← readStmt table { E0 with name := fun s => fs.findSome? (·.lookup s) } st
      code := code.push (g, o)
      lits := lits ++ r.lits
      chains := chains.push blocks
  -- a label's key in a chain of blocks: the innermost declaring it
  let names := labels.map (fun (l, b, _) => (l, b)) ++ tables.map (fun (l, c, _) => (l, c.headD 0))
  let keyIn := fun (chain : List Nat) (l : String) =>
    match chain.find? (fun b => names.contains (l, b)) with
    | some b => s!"{l}@{b}"
    | none => s!"{l}@0"   -- the outermost block, shared by a litmus file's thread bodies (the runner's format)
  let resolved := code.toList.zipIdx.map fun ((g, o), q) => match o with
    | .bra l => (g, Out.bra (keyIn (chains.getD q [0]) l))
    | .brx i t => (g, .brx i (keyIn (chains.getD q [0]) t))
    | o => (g, o)
  let tbls := tables.map fun (l, c, ls) => (s!"{l}@{c.headD 0}", ls.map (keyIn c))
  pure (⟨resolved.toArray, labels.map (fun (l, b, q) => (s!"{l}@{b}", q)), tbls⟩, lits.toList, next, nb, vns,
    frames.headD [])

/-- A body's variable declarations, laid out with the module's: not its registers, nor its calls' arguments
(`Bind.arg`). -/
def bodyVars (items : List BItem) : List Decl :=
  items.filterMap fun | .decl d => if d.space != "reg" && d.space != "param" then some d else none | _ => none

/-! ## A kernel -/

/-- Whether a statement of `ss` pairs CTAs: one naming `.cta_group::2`, a copy included (S:22391–22392). Each CTA then
needs its peer, the CTA whose rank differs in the last bit (S:41076–41077). -/
def needsPeers (ss : List Stmt) : Bool := ss.any (·.ctaGroup == some "cta_group::2")

/-- **Checks the cluster a program is read at** (`KDecoded.cluster`, or a litmus launch's in `readLitmus`), for its
statements `ss`. Not covered: a cluster of other than 1 to 32 CTAs, a rank being a bit of a CTA mask of at most 32 bits
(S:45152–45154, `Env.rank`). Refused: an odd number of CTAs where a statement needs a peer (`needsPeers`), the last
rank having none (S:41076–41077; ptxas 13.3 accepts it). -/
def checkCluster (ss : List Stmt) (shape : Nat × Nat × Nat) : Except String Unit := do
  if !(0 < PTX.vol shape && PTX.vol shape ≤ 32) then
    throw "not covered: a cluster of no CTA or of more than 32 (a rank is a bit of a CTA mask, 32 bits at most, S:45152-45154; Env.rank)"
  if needsPeers ss && PTX.vol shape % 2 == 1 then
    throw "refused: .cta_group::2 in a cluster of an odd number of CTAs, whose last rank has no peer (S:41076-41077)"

/-- **The kernel decode** (`Kernel.lean`): a kernel's text read with no launch. The kernel is the `.entry` named
`name`, or with no name the module's one `.entry`; each `.entry` "defines a kernel entry point" (S:48474), the others
other kernels. Its variables are laid out (`PTX.buildLayout`, `Vars.of`), the entry's parameters and variables before
the module's, a `.shared` one only where a statement names it (`namedOf`). So the `.extern .shared` array a statement
names sits after the static `.shared` variables with no bytes of its own; the launch gives its bytes
(`KDecoded.vars`). `buildLayout` does not cover any other named `.extern .shared` declaration. The code gives the
fixed special registers its first register slots, in order of use. The entry's body is a block inside its
parameters', inside the module's. It is read at one cluster (`KDecoded.cluster`), as `checkCluster` admits.
Not covered: a module-level `.param` variable (S:3084–3087). Refused: a module not beginning with `.version` and
`.target` (S:1890–1891); a target `targetsOf` refuses; several `.entry` declarations and no name; a `setmaxnreg.inc` no
release can serve (`registerPool`). The module's `.const` variables (S:3007–3025) are laid out nowhere: `ld.const` is
refused (`ld`), and a word naming one names nothing, so is not covered. -/
def decodeKernelTextAt (requested : Option (Nat × Nat × Nat)) (text : String) (name : Option String := none) : Except String KDecoded := do
  let some ts := lex text | throw "lex"
  -- each module begins with `.version` and then `.target` (S:1890–1891; ptxas 13.3: "Missing .version directive at
  -- start of file", "Missing .target directive at start of file")
  let .word ".version" :: .word _ :: .word ".target" :: ts := ts
    | throw "refused: a module not beginning with .version and .target (S:1890-1891)"
  let tops ← topsOf (← targetsOf ts)
  -- the address size holds throughout the module and is given once (S:48416, S:48419). The front end's generic windows
  -- are 64-bit (`cvta`, `sharedGeneric`), so a module whose address size is not 64 is refused; an omitted directive
  -- means 32 (S:48426)
  if tops.filterMap (fun | .addressSize n => some n | _ => none) != [64] then
    throw "refused: a module whose address size is not 64 (omitted defaults to 32, S:48426; given once, S:48419; the front end's generic windows are 64-bit)"
  let (entry, ps, dirs, body) ← match tops.filterMap fun
      | .entry nm ps dirs body => if name.all (· == nm) then some (nm, ps, dirs, body) else none | _ => none with
    | [e] => pure e
    | [] => throw "not covered: no .entry (of the name given)"
    | _ => throw s!"refused: multiple .entry declarations, {if name.isSome then "one name twice" else "none named"} (S:48465-48478)"
  PTX.checkEntryDirectives dirs
  let stmts := body.filterMap fun | .stmt s => some s | _ => none
  registerPool dirs (dirs.findSome? fun | .reqntid e | .maxntid e => some (PTX.vol e) | _ => none) stmts
  -- `paired`: the `tcgen05` group (S:41557); `needsPeers`: any `.cta_group::2`, a copy's included (S:22391–22392). So
  -- a kernel that pairs only its copies is read at clusters of 2 with `tcgen05` unpaired (`ClusterLaunch.mixed_groups`)
  let paired ← kernelGroup stmts
  let required := dirs.findSome? fun | .reqnctapercluster e => some e | _ => none
  if requested.any (fun shape => required.any (· != shape)) then
    throw "refused: launch cluster conflicts with .reqnctapercluster"
  let cluster := (requested.orElse fun _ => required).getD
    (if needsPeers stmts then 2 else 1, 1, 1)
  checkCluster stmts cluster
  let declarations := tops.filterMap fun | .decl d => some d | _ => none
  if declarations.any (·.space == "param") then throw "not covered: a .param variable outside an .entry (S:3084-3087)"
  if declarations.any (·.space == "reg") then throw "refused: a .reg at module scope (ptxas: \"not allowed with ABI\")"
  checkVarDecls declarations ps body (some entry)
  let body ← lowerPolicies body
  let modDecls := declarations.filter (·.space != "const")
  let (texts, decls) ← varsOf (modDecls ++ ps ++ bodyVars body)
  let names := apart texts
  let named ← namedOf texts decls [entry] body
  let ext := decls.flatMap fun d =>
    if d.linkage == .extern && d.space == .shared then d.items.filter (named.contains ·.varId) else []
  let layout ← PTX.buildLayout (decls.drop modDecls.length ++ decls.take modDecls.length) named
  let V ← Vars.of names layout
  let used := launchedUsedOf body
  let (sreg, initial) := launchedSlots used
  let E : Names := { name := fun _ => none, sreg, cluster := PTX.vol cluster }
  let nm := (modDecls.map (·.items.length)).sum
  let frames := [[], frameOf V texts names (List.range' nm ps.length), frameOf V texts names (List.range nm)]
  let ((b, _, _, _, _, _), st) ← (readBody E V frames initial.regs.length (names.toList.drop (nm + ps.length)) body).run initial
  let (body, _) ← codeOf [b]
  pure { body, sregs := used, V, ext := ext.head?.map fun i => names.getD i.varId "", dirs, cluster, paired,
         warned := st.warned }

/-- Decode using the directive or the default cluster. For a launch whose
    driver supplies its cluster shape use `decodeKernelTextAt (some shape)`.
    As before, launch legality is checked separately by `KLaunch.Admits`. -/
def decodeKernelText (text : String) (name : Option String := none) : Except String KDecoded :=
  decodeKernelTextAt none text name

/-! ## A litmus file -/

/-- The words of a litmus file's header line. -/
def words (raw : String) : List String :=
  ((raw.replace "\t" " ").splitOn " ").map (·.trimAscii.toString) |>.filter (· != "")

/-- A litmus file's line as its reader takes it: none for a blank line or a comment, else whether it is indented (a
thread body's) and its text. -/
def lineOf (raw : String) : Option (Bool × String) :=
  let line := raw.trimAscii.toString
  if line.isEmpty || line.startsWith "#" then none else some (raw.startsWith " " || raw.startsWith "\t", line)

/-- A litmus file as read (the runner's format, `Tools/Runner.lean`'s module doc): its header in the launch's terms
(`PTX.LitmusFile`, which holds its variables but no thread bodies), its register declarations and its threads'
bodies. -/
structure LRead where
  L : PTX.LitmusFile
  regs : List Decl
  bodies : List (List BItem)

/-- The tokens of a line, or the error. -/
def toks (s : String) : Except String (List Tok) := match lex s with
  | some ts => pure ts
  | none => throw s!"lex: {s}"

def readHeader (src : String) : Except String LRead := do
  let mut grid := (1, 1, 1)
  let mut block := 1
  let mut cluster := (1, 1, 1)
  let mut arch : Option Nat := none
  let mut dirs : Array PTX.EntryDir := #[]
  let mut threads : Array PTX.LitmusThread := #[]
  let mut bodies : Array (List BItem) := #[]   -- in thread order, in step with `threads`
  let mut cur : Option (Nat × Nat × Array String) := none
  let mut decls : Array (Bool × Decl) := #[]   -- `decl` (`false`) and `local` (`true`) variables, in order
  let mut regs : Array Decl := #[]
  let mut later : Array (Array String → Except String PTX.TmapDecl) := #[]
  -- the current thread's indented lines read as a body, in step with `threads`
  let close : Nat × Nat × Array String → Except String (PTX.LitmusThread × List BItem) := fun (c, t, ls) => do
    let ts ← toks ("\n".intercalate ls.toList)
    let (b, r) ← bodyOf (ts ++ [.punct '}'])   -- a thread's body ends with its lines
    if !r.isEmpty then throw "a thread body's unmatched }"
    pure ({ cta := c, tid := t }, b)
  for raw in src.splitOn "\n" do
    let some (indented, line) := lineOf raw | continue
    if indented then
      match cur with
      | some (c, t, ls) => cur := some (c, t, ls.push line)
      | none => throw s!"indented line outside thread: `{line}`"
      continue
    if let some th := cur then let (t, b) ← close th; threads := threads.push t; bodies := bodies.push b
    cur := none
    let ws := words raw
    let head := ws.headD ""
    -- kept, not read; the outcome and its expectations are the checker's (`Runner.testOf`)
    if ["name", "records", "status", "note", "expect", "program", "reads", "values", "final"].contains head then continue
    let rest := (line.drop head.length).toString.trimAscii.toString
    match ws with
    | ["grid", n] => grid := (← natOf n, 1, 1)
    | ["grid", x, y, z] => grid := (← natOf x, ← natOf y, ← natOf z)
    | ["block", n] => block := ← natOf n
    | ["cluster", n] => cluster := (← natOf n, 1, 1)
    | ["cluster", x, y, z] => cluster := (← natOf x, ← natOf y, ← natOf z)
    | ["arch", n] =>
      if arch.isSome then throw "an arch given twice"
      let a ← natOf n
      checkTarget s!"sm_{a}" s!"arch {n}"
      arch := some a
    | ["thread", c, t] => cur := some (← natOf c, ← natOf t, #[])
    | "decl" :: _ | "local" :: _ =>
      let (d, r) ← Decl.of true (← toks rest)
      if r != [.punct ';'] then throw s!"trailing tokens in `{line}`"
      if d.space == "reg" then
        if head == "decl" then throw "`decl` cannot declare `.reg`"
        regs := regs.push d
      else if head == "local" && d.space == "param" then
        throw "not covered: a local .param declaration outside a thread body (S:3084-3087)"
      else decls := decls.push (head == "local", d)
    | "directive" :: _ =>
      match ← toks rest with
      | .word d :: ts => do
        let (xs, r) ← natsOf ts
        if !r.isEmpty then throw s!"trailing tokens in `{line}`"
        dirs := dirs.push (← dirOf d xs)
      | _ => throw s!"unknown directive `{rest}`"
    | "tensormap" :: _ => later := later.push fun names => do
        let bad := s!"bad tensormap `{rest}`"
        let ts ← toks rest
        let group : String → List Tok → Except String (List Nat × List Tok) := fun kw ts => match ts with
          | .word k :: .punct '{' :: r =>
            if k != kw then throw bad else do
              let (ns, r) ← natsOf r
              match r with
              | .punct '}' :: r' => pure (ns, r')
              | _ => throw bad
          | _ => throw bad
        let .word v :: .punct '=' :: .word t :: .word tyS :: r := ts | throw bad
        let ty ← scalarOf (tyS.drop 1).toString
        let (dims, r) ← group "dims" r
        let (strides, r) ← group "strides" r
        let (box, r) ← group "box" r
        let (steps, r) ← group "steps" r
        if (match r.reverse with | .word "nan" :: .word "fill" :: _ => true | _ => false)
            || (match r with | .word "swizzle" :: .word "96" :: _ => true | _ => false) then
          throw s!"refused: a tensor map's fill or swizzle mode: tensormap {rest}"
        let some (span, atom) := (match r with
          | [.word "swizzle", .word "none"] => some (16, 16)
          | [.word "swizzle", .word n] => n.toNat?.map (·, 16)
          | [.word "swizzle", .word n, .word "atom", .word a] => do
              let a ← a.toNat?; if a == 16 then none else pure (← n.toNat?, a)
          | _ => none) | throw bad
        let (some vid, some tid) := (names.idxOf? v, names.idxOf? t) | throw bad
        pure { varId := vid, tensor := tid, ty, dims, strides, box, steps, span, atom }
    | _ => throw s!"unknown litmus line `{line}`"
  if let some th := cur then let (t, b) ← close th; threads := threads.push t; bodies := bodies.push b
  let headerDecls := decls.toList
  let (locals, moduleDecls) := headerDecls.partition (·.1)
  checkVarDecls (moduleDecls.map (·.2)) (regs.toList ++ locals.map (·.2)) bodies.toList.flatten
  let (names, vds) ← varsOf (headerDecls.map (·.2))
  let vars := (vds.zip (headerDecls.map (·.1))).map fun (v, local?) => (local?, v)
  pure ⟨{ varNames := names, grid, block, cluster, arch, vars, dirs := dirs.toList, threads := threads.toList,
          tmaps := ← later.toList.mapM (· names) }, regs.toList, bodies.toList⟩

/-- The registers the runner declares for every thread: `%r<32>`, `%rd<32>`, `%p<16>` and `%f<16>`. -/
def litmusRegDecls : List Decl :=
  [{ space := "reg", ty := "b32", items := [{ name := "%r", range := some 32 }] },
   { space := "reg", ty := "b64", items := [{ name := "%rd", range := some 32 }] },
   { space := "reg", ty := "pred", items := [{ name := "%p", range := some 16 }] },
   { space := "reg", ty := "f32", items := [{ name := "%f", range := some 16 }] }]

/-- A litmus file decoded: its program with its variables, its header as read (`PTX.LitmusFile`, with the header's
names as written), the numbers its program names, 0 first and each once (the checker's values, `Runner.searchOf`), and
what it read with a warning (`Warned`). -/
structure LitmusRead where
  d : Decoded
  V : Vars
  L : PTX.LitmusFile
  lits : List Nat
  warned : Warned

/-- A litmus text decoded. The runner's kernel is one block, inside the module's. The kernel's block holds the `local`
declarations, the runner's registers and every thread body, so a body's top-level declarations are in scope in the
bodies after it; the module's block holds the `decl` ones. A `thread c t` line's thread is at `pos grid c` in the grid
(`x` fastest) and at `(t, 0, 0)` in its CTA. A thread's warpgroup is the threads the file places in its CTA's aligned
group of `wgThreads` threads. The launch's cluster is one `checkCluster` admits, as a kernel's is. The program stands
for a module whose address size is 64: a litmus file has no module directives, so `decodeKernelText`'s check
(S:48416–48426) does not apply, and the front end's generic windows are 64-bit (`cvta`, `sharedGeneric`). Likewise it
stands for a target `checkTarget` accepts, above sm_75 (`arch a` is the target `sm_a`, `readHeader`). Its `arch` line
names the device, which fixes only an MMA's arithmetic (`Env.arch`, D15). -/
def readLitmus (text : String) : Except String LitmusRead := do
  let ⟨L, lregs, bodies⟩ ← readHeader text
  let (cfg, cdims) ← L.buildLaunch
  let nh := L.varNames.size
  let (btexts, bdecls) ← varsOf (bodies.flatMap bodyVars) nh
  let texts := L.varNames ++ btexts
  let names := apart texts
  let regs := fun (ds : List Decl) (n0 : Nat) =>
    ds.foldl (fun (acc, n) d => let rs := regNamesOf d n; (acc ++ rs.map fun (x, id, t) => (x, Bind.reg id t), n + rs.length))
      (([] : Frame), n0)
  let used := launchedUsedOf bodies.flatten
  let (sreg, initial) := launchedSlots used
  let (rtop, n1) := regs litmusRegDecls initial.regs.length
  let (ltop, n) := regs lregs n1
  let top := rtop ++ ltop
  onceEach (top.map (·.1))
  let mod := L.vars.filterMap fun (local?, d) => if local? then none else some d
  let ent := (L.vars.filterMap fun (local?, d) => if local? then some d else none) ++ bdecls
  let layout ← PTX.buildLayout (ent ++ mod) (← namedOf texts (mod ++ ent) (top.map (·.1)) bodies.flatten)
  let V ← Vars.of names layout
  let K : Clusters := ⟨cfg.grid, cdims⟩
  let stmts := bodies.flatten.filterMap fun | .stmt s => some s | _ => none
  registerPool L.dirs (some (PTX.vol cfg.block)) stmts
  let paired ← kernelGroup stmts
  checkCluster stmts cdims
  let E : Names := { name := fun _ => none, cluster := PTX.vol cdims, sreg }
  -- each header variable, whether a `local` line declares it (in the kernel's block) or a `decl` line (the module's)
  let inKernel := L.vars.flatMap fun (local?, d) => d.items.map fun _ => local?
  let modFrame := frameOf V texts names ((List.range nh).filter (inKernel[·]? == some false))
  let kernel : Frame :=
    frameOf V texts names ((List.range nh).filter (inKernel[·]? == some true)) ++ top
  let step := fun (acc : List Body × List Nat × Nat × Nat × List String × Frame) (b : List BItem) => do
    let (bs, ls, k, nb, vns, f) := acc
    let (b, ls', k, nb, vns, f) ← readBody E V [f, modFrame] k vns b nb
    pure (bs ++ [b], ls ++ ls', k, nb, vns, f)
  let ((bs, lits, _, _, _, _), st) ← ((bodies.foldlM step ([], [], n, 1, names.toList.drop nh, kernel) : DM _)).run initial
  let (code, starts) ← codeOf bs
  let ths0 := L.threads.map fun t => (t.cta, t.tid)
  let ctas := (ths0.map (·.1)).eraseDups
  let ths := ths0.zip starts
  let maps ← L.tmaps.mapM fun d => tmapOf V names d
  if (maps.map (·.1)).eraseDups.length != maps.length then throw "not covered: two tensor maps for one variable"
  let arch := L.arch.getD Env.b300
  for (_, i) in code do
    if let .mmaSync elt acc .. := i then
      if (Numerics.Key.sync elt acc arch).check.toOption.isNone then
        throw s!"refused: mma.sync on arch {arch} (unmeasured in MMA-Sim, D15; S:34102-34310)"
  let threads := ths.map fun ((cta, tid), e) =>
    let warps := ((ths.filter (·.1.1 == cta)).map (·.1.2 / 32)).eraseDups.length
    let cluSize := (ths.filter fun th => K.clu th.1.1 == K.clu cta).length
    let wgLanes := ((ths.filter fun th => th.1.1 == cta && th.1.2 / wgThreads == tid / wgThreads).map fun th =>
      2 ^ (th.1.2 % wgThreads)).sum
    let env := threadEnv K cfg.block cta tid code e used (V.locateIn K cta tid)
      arch maps paired warps cluSize wgLanes
    { cta, env : Thr }
  let places := (ths.map (·.1)).eraseDups
  let bytes := V.vars.flatMap fun v => match v.space with
    | .shared => ctas.flatMap fun k => (List.range v.size).map fun b => (Loc.byte v.name (some (k, none)) b, none)
    | .local => places.flatMap fun (c, t) => (List.range v.size).map fun b => (Loc.byte v.name (some (c, some t)) b, none)
    | _ => (List.range v.size).map fun b => (Loc.byte v.name none b,
      if b < 128 && L.tmaps.any fun d => names[d.varId]? == some v.name then none
      else some (v.initByte b))
  pure ⟨{ threads, bytes, clusters := K, answer := clcAnswer K }, V, L,
    (0 :: lits).eraseDups, st.warned⟩

end Lachesis.Front
