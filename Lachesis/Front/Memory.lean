import Front.Kit
import Model.Step

/-!
# Memory, ordering and warp collectives

The table's entries for loads, stores and atomics, fences and barriers, mbarriers, and the warp-wide collectives. Each
entry cites its instruction's syntax block and reads the qualifiers it spells and its operands in their order.
-/

namespace Lachesis.Front

/-! ## Memory -/

/-- `ld`'s and `st`'s types (S:17798–17806, S:18322–18328). -/
def memTys : List String :=
  ["b8", "b16", "b32", "b64", "b128", "u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64", "f32", "f64"]

/-- A state space's window (S:3279–3292, S:17793): `.shared` is `.shared::cta` (S:17811, S:18338); `.const` is not
read. -/
def spaceWins : List (String × Win) :=
  [("global", .sp .global), ("shared", .sp .shared), ("shared::cta", .sp .shared), ("shared::cluster", .cluster),
   ("local", .sp .local)]

/-- The strength of an `ld` or `st` (S:17779–17787, S:18303–18310): weak for no `.sem` or `.weak`, `.relaxed.sys` for
`.volatile` (S:6983–6985), and `.relaxed` or the instruction's own order (`strong`), each with its scope. -/
def strengthOf {O : Type} (relaxed : O) (strong : String × O) (sem : Option String) (sc : Option Scope) : R (Strength O) :=
  match sem, sc with
  | none, none | some "weak", none => pure .weak
  | some "volatile", none => pure (.strong relaxed sysScope)
  | some s, some sc => match [("relaxed", relaxed), strong].lookup s with
    | some o => pure (.strong o sc)
    | none => throw "a scope without a strong .sem"
  | _, _ => throw "a strong .sem without a scope, or a scope without one"

/-- A vector's arity (`.v2`, `.v4`, `.v8`; S:17802, S:18098, S:18322). -/
def arity : R Nat := do pure ((← one [("v2", 2), ("v4", 4), ("v8", 8)]).getD 1)

/-- The window of an access. A 256-bit access, `.v8` of a 32-bit type or `.v4` of a 64-bit one, is in `.global`, its
generic addressing pointing to `.global` only (S:17880–17889, S:18120–18128, S:18381–18389). It is ill-formed in
another space, as is a `.v8` of another type, which is no 256-bit access (S:17880–17882, S:18120–18122,
S:18381–18383). -/
def wideOf (n : Nat) (t : PTX.Ty) (w : Win) : R Win :=
  if n * t.width == 256 then match w with
    | .generic | .sp .global => pure (.sp .global)
    | _ => refuse "ill-formed: a 256-bit access outside .global (S:17880-17889, S:18120-18128, S:18381-18389)"
  else if n == 8 then refuse "ill-formed: .v8 of a type other than a 32-bit one (S:17880-17882, S:18120-18122, S:18381-18383)"
  else pure w

/-- `.level::prefetch_size` (`.L2::64B`, `.L2::128B` or `.L2::256B`), "treated as a performance hint only"
(S:17911–17920, S:18151–18156, S:20914–20922): read with no meaning where the access names `.global` (`w`). Refused by
name elsewhere: it "may only be used with .global state space and with generic addressing where the address points to
.global state space", and is undefined off it (S:17916–17918). -/
def prefetchSize (w : Win) : R Unit := do
  if (← oneOf ["L2::64B", "L2::128B", "L2::256B"]).isSome && w != .sp .global then
    refuse "a prefetch size without .global (generic addressing off .global undefined, S:17916-17918)"

/-- The qualifiers `ld` and `st` share (S:17779–17801, S:18303–18325), as `atomic` reads those of `atom` and `red`: the
`.sem` with its scope (`strengthOf`: none, `.weak`, `.volatile`, `.relaxed` or the form's own order `own`), the state
space (from `wins`), the vector and the type. A scoped `.sem` takes `.global`, `.shared` or generic addressing, and
`.volatile` also takes `.local` (S:17855–17875, S:18359–18379). Refused by name: a strong or vector `.b128`, beyond the
memory model's 64-bit scalars (S:6857–6858; a weak one is D-B128's, at `ld`). -/
def access {O : Type} (relaxed : O) (own : String × O) (wins : List (String × Win)) :
    R (Option String × Strength O × Win × Nat × PTX.Ty) := do
  let semS ← oneOf ["weak", "volatile", "relaxed", own.1]
  let s ← strengthOf relaxed own semS (← one scopes)
  let w := (← one wins).getD .generic
  let n ← arity
  let t ← ty memTys
  unless semS.all (· == "weak") || (match w with
    | .generic | .sp .global | .sp .shared | .cluster => true
    | .sp .local => semS == some "volatile"
    | _ => false) do
    throw "a scoped .sem takes only .global, .shared or generic addressing; .volatile also takes .local (S:17855-17875, S:18359-18379)"
  if t.width == 128 && (!(s matches .weak) || n != 1) then
    refuse "a strong or vector .b128 access (beyond the memory model's 64-bit scalars, S:6857–6858)"
  pure (semS, s, w, n, t)

/-- `ld{.sem.scope}{.ss}{.cop}{.vec}.type d, [a]` (S:17779–17801) and `ld.global{.cop}.nc{.vec}.type d, [a]`
(S:18086–18092): one access of the type's size per element (S:6857–6860). The destination registers have the type's
width or, for an integer or bit-size type, a wider one; a signed value is sign-extended after the load (S:17946–17949,
S:8673–8675). `.nc` is a read the memory model does not order (`Instr.ldNc`), and a cache operator is a hint
(S:16856–16858). A kernel parameter may be addressed with `.param` or `.param::entry` (S:17818–17826). The `.sem`,
space, vector and type are read as `st`'s (`access`), and a prefetch size is a hint (`prefetchSize`). Refused by name:
a sink element (S:17902–17910), and `ld.const` (S:3009–3010; a module's `.const` variables are laid out nowhere,
`decodeKernelText`).

Departure from PTX (choice, looser): D-B128. A weak `.b128` access is one access of 16 bytes. The memory model's
scalars stop at 64 bits (S:6857–6858), leaving a 16-byte access without a reading; the nearest, a vector's, is two
8-byte halves (S:6859–6861). A weak operation is morally strong only with its own thread's (S:7102–7104), so one access
and two halves decide the same races, and the same values wherever the program does not race. Where it races, one
access forbids taking its halves from two overlapping writes (`co` orders whole writes), which two halves admit.
PTX: S:6857–6861, S:7102–7104. Basis: one access is the simpler reading, and a racy program is bad either way, so no
verdict differs. The machines never split an aligned 16-byte access between its halves: on B300, A100 and H200, strong
`.b128` and `v4` global accesses never tore, nor did an 8-byte load overlapping half of one (T011, T035, T059, T1122).
Tests: `litmus/memory/b128-racing-stores-halves-from-two-writers-races` and its vector twin
`v2-u64-racing-stores-halves-from-two-writers-races`: the model judges both bad (a race), forbidding the first's
outcome and admitting the second's. -/
def ld : Form := do
  refuseQ (· == "const") "ld.const (S:3009-3010)"
  let nc ← flag "nc"
  let (semS, s, w, n, t) ← access Rd.relaxed ("acquire", .acquire) (spaceWins ++ [("param", .sp .param), ("param::entry", .sp .param)])
  prefetchSize w
  if semS.all (· == "weak") then  -- only a weak load names one (S:17779-17800; ptxas rejects .acquire with .cg)
    ignore (if nc then ["ca", "cg", "cs"] else ["ca", "cg", "cs", "lu", "cv"])
      "a cache operator, a performance hint that does not change the memory consistency behavior (S:16856-16858)"
  if nc && (semS.isSome || w != .sp .global) then throw "ld.nc is ld.global.nc without .sem"
  let xs ← vecOf n (← next)
  if xs.any (· matches .sink) then
    refuse "a load's sink `_` element (its location is not read, S:17902–17910; `Instr.ld` reads each element)"
  let rw ← regWidth t xs
  let ds ← xs.mapM (dstOf (.bits rw))
  let a ← mem w
  let ext := if t matches .s _ then
    if rw != t.width then ds.map fun d => Instr.alu (.cvt rw t.width true) d [.reg d] else [] else []
  let ww ← wideOf n t w
  pure (.ins ((if nc then Instr.ldNc (t.width / 8) ds a else .ld s ww (t.width / 8) ds a) :: ext))

/-- `st{.sem.scope}{.ss}{.cop}{.vec}.type [a], b` (S:18303–18325): one access of the type's size per element, from
sources of one width (registers or literals: D-LIT, `vecOf`). The `.sem`, space, vector and type are read as `ld`'s
(`access`). An `st.param{::func}` (S:18339–18341) to a call's argument (`Bind.arg`) decodes to no line, since no call
the front end takes reads it (D-RT); its sources are read as `st`'s and dropped. Refused by name: `st.param` to any
other variable, a kernel parameter included (read-only, S:2921–2928). A weak `.b128` is one access of 16 bytes
(D-B128, at `ld`). -/
def st : Form := do
  if ← flag "async" then
    ignore ["weak"] "default store semantics"
    need "space" [("shared::cluster", ())]
    need "completion" [("mbarrier::complete_tx::bytes", ())]
    let n := if ← flag "v4" then 4 else 1
    need "type" [("b32", ())]
    let a ← mem .cluster
    let vs ← vecOf n (← next)
    let xs ← vs.mapM (srcOf (.b 32))
    return .ins [.stAsync a xs (← mem .cluster)]
  refuseQ (· == "bulk") "st.bulk (S:18753-18800)"
  if (← oneOf ["param", "param::func"]).isSome then
    let n := (← one [("v2", 2), ("v4", 4)]).getD 1
    let t ← ty (PTX.types.map (·.1))
    let (x, _) ← addrOf "an address" (← next)
    let some .arg := (← read).name x | refuse "st.param{::func} to a variable other than a call's argument (S:18339-18341, S:2921-2928)"
    let xs ← vecOf n (← next)
    let _ ← xs.mapM (srcOf (t.at (← regWidth t xs)))
    return .ins []
  let (semS, s, w, n, t) ← access Wr.relaxed ("release", .release) spaceWins
  if semS.all (· == "weak") then
    ignore ["wb", "cg", "cs", "wt"] "a cache operator (S:16856-16858)"
  let aO ← next
  let xs ← vecOf n (← next)
  let rw ← regWidth t xs
  let a ← memOf w aO
  pure (.ins [.st s (← wideOf n t w) (t.width / 8) a (← xs.mapM (srcOf (t.at rw)))])

/-- The integer types `atom` reads, each with its operations and their meanings (Table 41, S:27304–27428). `add`,
`and`, `or`, `xor`, `min` and `max` are the register computation on the old value and `b`. -/
def atomInts : List (String × List (String × (Nat → Bool → AtomOp))) :=
  let ar : List (String × (Nat → Bool → AtomOp)) :=
    [("add", fun w _ => .alu (.add w)), ("min", fun w sg => .alu (.min w sg)), ("max", fun w sg => .alu (.max w sg))]
  let bit : List (String × (Nat → Bool → AtomOp)) :=
    [("and", fun w _ => .alu (.and w)), ("or", fun w _ => .alu (.or w)), ("xor", fun w _ => .alu (.xor w)),
     ("exch", fun _ _ => .exch), ("cas", fun _ _ => .cas)]
  [("u32", ar ++ [("inc", fun _ _ => .inc), ("dec", fun _ _ => .dec)]), ("s32", ar), ("u64", ar),
   ("s64", ar.filter (·.1 != "add")), ("b32", bit), ("b64", bit)]

/-- A plain `.f32` atomic add flushes subnormals to sign-preserving zero in global memory and preserves them in
shared memory (S:27503–27505, S:27913–27915; T903). A generic window leaves the space open. The 16-bit formats
require `.noftz` (S:27505–27512), and `.f64` supports subnormals (S:11208–11209). -/
def fltAtomFtz (f : Float.Fmt) (w : Win) : Option Bool :=
  if f = Float.f32 then
    match w with
    | .generic => none
    | .sp .global => some true
    | _ => some false
  else some false

/-- The type and operation that `atom`, `red` and `cp.reduce` read. An integer type takes its operations
(`atomInts`), `exch` and `cas` only where `swaps`, since `red` and `cp.reduce` have neither (S:27683–27685,
S:21455–21457). A float type takes `add`, the exact sum rounded to nearest even on one element (`AluOp.flt`, S:27498,
S:21499; the form applies it to each element of a register), flushing subnormals as `ftz` decides; a format for which
`ftz` decides nothing is refused. `.noftz` is required on 16-bit float elements and refused on `.add.f32` (S:27243,
S:27256; S:27677, S:27688; S:21500–21503; T905, ptxas 13.4). -/
def atomOp (fts : List String) (ftz : Float.Fmt → Option Bool) (swaps : Bool) : R (PTX.Ty × Nat × AtomOp) := do
  let (ts, t) ← tyNamed (atomInts.map (·.1) ++ fts)
  if let .f fmt k := t then
    if t.width / k == 16 then need "add.noftz (S:27243, S:27677, S:21500)" [("noftz", ())]
    need "operation" [("add", ())]
    if fmt = Float.f32 then
      refuseQ (· == "noftz")
        "atom/red/cp.reduce .add.noftz.f32 (S:27243, S:27256, S:27677, S:27688, S:21502-21503; T905)"
    let some z := ftz fmt |
      refuse "generic atom/red .add.f32 (state space determines flushing, S:27503-27505, S:27913-27915)"
    return (t, k, .alu (.flt .add fmt 1 .rn z false))
  let some ops := atomInts.lookup ts | throw s!"{ts}: no operations"
  let op ← need "operation" (ops.map fun (s, f) => (s, f t.width t.signed))
  if !swaps && (op == .exch || op == .cas) then
    throw "red and cp.reduce have no exch or cas (S:27683-27685, S:21455-21457)"
  pure (t, 1, op)

/-- The qualifiers `atom` and `red` share (S:27240–27299, S:27665–27712): a `.sem` among the form's own (`sems`;
`.relaxed` where none is given), a scope (`.gpu` where none is given), and `.global`, `.shared{::cta,::cluster}` or
generic addressing (S:27245, S:27282–27284, S:27679, S:27710–27712); then the type and operation (`atomOp`).
Subnormals flush as `fltAtomFtz` decides, so a generic `.add.f32`, which can reach either window, is refused
(S:27503–27505, S:27913–27915). -/
def atomic (sems : List (String × Rd × Wr)) (fts : List String) (swaps : Bool) :
    R (Strength (Rd × Wr) × Win × PTX.Ty × Nat × AtomOp) := do
  let o := (← one sems).getD (.relaxed, .relaxed)
  let s := Strength.strong o ((← one scopes).getD .gpu)
  let w := (← one (spaceWins.filter (·.1 != "local"))).getD .generic
  let (t, k, op) ← atomOp fts (fltAtomFtz · w) swaps
  pure (s, w, t, k, op)

/-- `atom{.sem}{.scope}{.space}.op.type d, [a], b{, c}` (S:27240–27299; `atomic`), `c` only with `.cas`. -/
def atom : Form := do
  let (s, w, t, _, op) ← atomic [("relaxed", (.relaxed, .relaxed)), ("acquire", (.acquire, .relaxed)),
    ("release", (.relaxed, .release)), ("acq_rel", (.acquire, .release))] ["f32", "f64", "f16", "bf16"] true
  let d ← dst t
  let a ← mem w
  let b ← src t
  let c ← if op == .cas then do pure [← src t] else pure []
  pure (.ins [.atom s w (t.width / 8) op d a (b :: c)])

/-! ## Fences and barriers -/

/-- `fence{.sem}.scope` (S:26980–27013; `.acq_rel` where none is given, S:27038–27039) and
`fence.mbarrier_init.release.cluster` (S:26988–26991): `Fence.thread`, `Fence.mbarInit`. -/
def fence : Form := do
  refuseQ (·.startsWith "sync_restrict::") "fence{.proxy.async::generic}.sem.sync_restrict (S:26983, S:26997)"
  if ← flag "mbarrier_init" then
    need "semantics" [("release", ())]
    need "scope" [("cluster", ())]
    return .ins [.fence .mbarInit]
  let o := (← one [("sc", FOrd.sc), ("acq_rel", .acqRel), ("acquire", .acquire), ("release", .release)]).getD .acqRel
  pure (.ins [.fence (.thread o (← need "scope" scopes))])

/-- The windows a bulk copy names (S:21101–21210: `.dst`, `.src`) and an async proxy fence (S:26980–27013). -/
def bulkWins : List (String × Win) := [("global", .sp .global), ("shared::cta", .sp .shared), ("shared::cluster", .cluster)]

/-- `fence.proxy.async{.global|.shared::cta|.shared::cluster}` (S:26980–27013, S:27095–27125), and its synonym
`membar.proxy` (S:27108): the async proxy fence of the window named, or of all memory where none is. -/
def fenceProxy : Form := do
  refuseQ (·.startsWith "sync_restrict::") "fence{.proxy.async::generic}.sem.sync_restrict (S:26983, S:26997)"
  if !(← flag "async") then refuse "a proxy fence other than fence.proxy.async: .alias, fabric (S:26990-27014)"
  let w := (← one bulkWins).getD .generic
  pure (.ins [.fence (.proxy w)])

/-- `membar.{cta,gl,sys}`: `fence.sc` at scope `.cta`, `.gpu` or `.sys` (S:27074–27076, S:6799–6800). -/
def membar : Form := do
  pure (.ins [.fence (.thread .sc (← need "level" [("cta", Scope.cta), ("gl", .gpu), ("sys", sysScope)]))])

/-- `barrier{.cta}.sync{.aligned} a{, b}`, `barrier{.cta}.arrive{.aligned} a, b` and `bar{.cta}.sync a{, b}`,
`bar{.cta}.arrive a, b` (S:26668–26677; `bar` is `barrier.aligned`, S:26755–26757): `Instr.bar` on `.u32` operands,
an omitted count read as 0 (`Env.barCount`). An immediate id or count that no step takes is refused, as ptxas rejects
it (S:26691–26696). `.aligned` is dropped: every warp meeting is at one line (D-WARP). -/
def barrier (named : Bool) : Form := do
  refuseQ (· == "red") "bar.red / barrier.red (S:26675)"
  ignore ["cta"] "barrier.cta is barrier, the CTA its only scope (S:26668-26677)"
  if !named then ignore ["aligned"] "every warp meeting is at one line (D-WARP; S:26734, S:26763)"
  let wait ← need "sync or arrive" [("sync", true), ("arrive", false)]
  let b ← src (.u 32)
  let n ← if wait then (do match ← next? with | some o => srcOf (.u 32) o | none => pure (.imm 0)) else src (.u 32)
  let s : TState Reg := { regs := fun _ => none }
  let idOk := match b with | .imm _ => (s.barId noLaunch b).isSome | _ => true
  let nOk := match n with | .imm v => (noLaunch.barCount v wait).isSome | _ => true
  if !(idOk && nOk) then
    refuse "a CTA barrier's immediate id or thread count no step takes (S:26691–26696; ptxas rejects it)"
  pure (.ins [.bar b n wait])

/-- `bar.warp.sync membermask` (S:26846–26863), its membermask read by `maskOpd`. -/
def barWarp : Form := do pure (.ins [.barWarp (← maskOpd (← next))])

/-- `barrier.cluster.arrive{.sem}{.aligned}` (`.release` where none is given) and
`barrier.cluster.wait{.acquire}{.aligned}` (S:26896–26942). -/
def cluArrive : Form := do
  ignore ["aligned"] "every warp meeting is at one line (D-WARP; S:26939-26942)"
  pure (.ins [.cluArrive ((← one [("release", Wr.release), ("relaxed", .relaxed)]).getD .release)])

def cluWait : Form := do
  ignore ["aligned"] "every warp meeting is at one line (D-WARP; S:26939-26942)"
  ignore ["acquire"] "the wait's one semantics, assumed when absent (S:26936-26937)"
  pure (.ins [.cluWait])

/-! ## Mbarriers -/

/-- The windows an mbarrier is named in: `.shared{::cta}` (S:29115), and with `.shared::cluster` (`anyShared`,
S:29446). A generic address is refused by name (`mbSpace`): these entries read no generic form. -/
def ctaShared : List (String × Win) := [("shared", .sp .shared), ("shared::cta", .sp .shared)]
def anyShared : List (String × Win) := ctaShared ++ [("shared::cluster", .cluster)]

def mbSpace (xs : List (String × Win)) : R Win := do
  let some w ← one xs | refuse "a generic mbarrier address (S:29145; no form reads one)"
  need "type" [("b64", ())]
  pure w

/-- An mbarrier count: an immediate in its range (`mbCount`), read as written, one outside it being refused as ptxas
range-checks it (S:29127–29130, S:29474–29475); or a 32-bit register. -/
def countOf (o : Opd) : R (Src Reg) := do
  match ← natLit? o with
  | some v => if (mbCount v).isSome then pure (.imm v) else
    refuse "an mbarrier count outside [1, 2^20 - 1] (S:29127-29130, S:29474-29475, S:28812-28846)"
  | none => srcOf (.b 32) o

/-- `mbarrier.init{.shared{::cta}}.b64 [a], count` (S:29111–29130) and `mbarrier.inval{.shared{::cta}}.b64 [a]`
(S:29193–29197). -/
def mbInit : Form := do
  let w ← mbSpace ctaShared
  let a ← mem w
  pure (.ins [.mbInit a (← countOf (← next))])

def mbInval : Form := do
  let w ← mbSpace ctaShared
  pure (.ins [.mbInval (← mem w)])

/-- An mbarrier operation's `.sem.scope`, given together or not at all (S:29954, S:29876): a `.sem` spelled in `sems`,
and the scope `.cta` or `.cluster`. -/
def mbOrder {α : Type} (sems : List (String × α)) : R (Option (α × Scope)) := do
  match ← one sems, ← one [("cta", Scope.cta), ("cluster", .cluster)] with
  | none, none => pure none
  | some s, some c => pure (some (s, c))
  | _, _ => throw ".sem and .scope are given together (S:29954, S:29876)"

/-- `mbarrier.expect_tx{.relaxed.scope}{.space}.b64 [a], tx` and `mbarrier.complete_tx…` (S:29268–29365):
`.relaxed.cta` where none is given, `.relaxed` being the one `.sem` (S:29274, S:29357). The multicast forms are not
read. -/
def mbTx (expect : Bool) : Form := do
  let sc := ((← mbOrder [("relaxed", ())]).map (·.2)).getD .cta
  let w ← mbSpace anyShared
  let a ← mem w
  let tx ← src (.b 32)
  pure (.ins [.mbTx expect sc w a tx])

/-- `mbarrier.arrive{.expect_tx}{.sem.scope}{.space}.b64 state, [a]{, n}` (S:29435–29452): `.release.cta` where none
is given, and a count of 1 where none is given and with `.expect_tx`, whose operand is the transaction count. On
`.shared::cluster` the state is the sink (S:29441, S:29443). `.noComplete` and the multicast forms are not read. -/
def mbArrive : Form := do
  let expTx ← flag "expect_tx"
  let (o, sc) := (← mbOrder [("release", Wr.release), ("relaxed", .relaxed)]).getD (.release, .cta)
  let w ← mbSpace anyShared
  let dO ← next
  if w == .cluster && !(dO matches .sink) then refuse "ill-formed: an arrive on .shared::cluster returns no state (S:29441, S:29443)"
  let d ← dstOf (.bits 64) dO
  let a ← mem w
  let (n, tx) ← match expTx, ← next? with
    | true, some t => do pure (Src.imm 1, ← srcOf (.b 32) t)
    | false, none => pure (.imm 1, .imm 0)
    | false, some o => do pure (← countOf o, .imm 0)
    | true, none => throw "mbarrier.arrive.expect_tx without its transaction count"
  pure (.ins [.arrive (.strong (.relaxed, o) sc) w d a n tx])

/-- `mbarrier.{test,try}_wait{.parity}{.sem.scope}{.shared{::cta}}.b64 p, [a], phase{, hint}` (S:29846–29880): a
query of the phase, by its parity (`.parity`, 32 bits) or by a state (64 bits), `.acquire.cta` where none is given
(S:29945–29951). A `try_wait`'s time hint is an operand it reads. Its meaning is its loop's (`Loop.lean`). -/
def mbWait (isTry : Bool) : Form := do
  let par ← flag "parity"
  let (o, sc) := (← mbOrder [("acquire", Rd.acquire), ("relaxed", .relaxed)]).getD (.acquire, .cta)
  let w ← mbSpace ctaShared
  let .word p ← next | throw "waitComplete is a predicate register"
  let (d, _) ← regNamed (· == .pred) p
  let a ← mem w
  let (ph, x) ← if par then do pure (Phase.parity, ← src (.b 32)) else do pure (Phase.token, ← src (.b 64))
  let hint ← if isTry then (← next?).mapM (srcOf (.b 32)) else pure none
  pure (.query o sc d a ph x hint)

/-! ## Memory and collectives -/

/-- `red{.sem}{.scope}{.space}.op{.noftz}.type [a], b` (S:27665–28040; `atomic`), without `.exch` or `.cas`
(S:27683–27685), operating element by element for a packed type (S:27476–27478). -/
def red : Form := do
  refuseQ (· == "async") "red.async (S:28044)"
  let (s, w, t, k, op) ← atomic [("relaxed", (.relaxed, .relaxed)), ("release", (.relaxed, .release))]
    ["f32", "f64", "f16", "bf16", "f16x2", "bf16x2"] false
  let a ← mem w
  pure (.ins [.red s w (t.width / 8 / k) k op a [← src t]])

/-- `shfl.sync.mode.b32 d{|p}, a, b, c, membermask` (S:17316–17390), with a fresh `p` where none is given. -/
def shfl : Form := do
  need "sync" [("sync", ())]
  let md ← need "mode" [("up", ShflMode.up), ("down", .down), ("bfly", .bfly), ("idx", .idx)]
  need "type" [("b32", ())]
  let (d, p) ← match ← next with
    | .pipe a b => do pure (← dstOf (.bits 32) a, ← dstOf .pred b)
    | o => do pure (← dstOf (.bits 32) o, ← freshReg)
  let a ← src (.b 32)
  let b ← src (.b 32)
  let c ← src (.b 32)
  pure (.ins [.shfl md d p a b c (← maskOpd (← next))])

/-- `vote.sync.{all,any,uni}.pred d, {!}a, membermask` and `vote.sync.ballot.b32 d, {!}a, membermask` (S:28372–28419),
`a` a predicate register. -/
def vote : Form := do
  need "sync" [("sync", ())]
  let md ← need "mode" [("all", VoteMode.all), ("any", .any), ("uni", .uni), ("ballot", .ballot)]
  let t ← if md == .ballot then do need "type" [("b32", ())]; pure (PTX.Ty.b 32) else do need "type" [("pred", ())]; pure .pred
  let d ← dst t
  let (a, neg) ← match ← next with
    | .neg (.word s) => do pure ((← regNamed (· == .pred) s).1, true)
    | .word s => do pure ((← regNamed (· == .pred) s).1, false)
    | _ => throw "a vote on a predicate other than a register"
  pure (.ins [.vote md d (.reg a) neg (← maskOpd (← next))])

/-- `elect.sync d|p, membermask` (S:28672–28692). -/
def elect : Form := do
  need "sync" [("sync", ())]
  let .pipe a b ← next | throw "elect.sync d|p"
  let d ← dstOf (.bits 32) a
  let p ← dstOf .pred b
  pure (.ins [.elect d p (← maskOpd (← next))])

/-- `redux.sync.op.type d, a, membermask` (S:28536–28573): PTX's table of operations and types (S:28547–28552), each a
register computation at 32 bits, signed for `.s32` (S:28566–28573). -/
def redux : Form := do
  refuseQ (· == "f32") "redux.sync .f32 (S:28554)"
  need "sync" [("sync", ())]
  let opS ← need "operation" ([("add", "add"), ("min", "min"), ("max", "max"), ("and", "and"), ("or", "or"), ("xor", "xor")])
  let (ts, t) ← tyNamed ["u32", "s32", "b32"]
  let o ← match opS, ts with
    | "add", "u32" | "add", "s32" => pure (AluOp.add 32)
    | "min", "u32" => pure (.min 32 false) | "min", "s32" => pure (.min 32 true)
    | "max", "u32" => pure (.max 32 false) | "max", "s32" => pure (.max 32 true)
    | "and", "b32" => pure (.and 32) | "or", "b32" => pure (.or 32) | "xor", "b32" => pure (.xor 32)
    | _, _ => throw s!"redux.sync.{opS}.{ts}, no PTX combination (S:28547–28552)"
  let d ← dst t
  let a ← src t
  pure (.ins [.redux o d a (← maskOpd (← next))])

/-- `activemask.b32 d` (S:28512–28524). -/
def activemask : Form := do need "type" [("b32", ())]; pure (.ins [.activemask (← dst (.b 32))])

/-- `mapa.shared::cluster.{u32,u64} d, a, b` (S:20536–20553): `Instr.mapa`. Generic `mapa` is not covered. -/
def mapa : Form := do
  need "state space" [("shared::cluster", ())]
  let t ← ty ["u32", "u64"]
  let d ← dst t
  let a ← src t
  pure (.ins [.mapa d a (← src (.u 32))])
end Lachesis.Front
