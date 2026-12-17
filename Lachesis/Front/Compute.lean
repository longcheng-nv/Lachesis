import Front.Kit

/-!
# Register computations

Entries for the PTX instructions that only write registers from their operands: integer, bit and floating-point
arithmetic, comparisons, moves and conversions. Each cites its syntax block, reads the qualifiers the block spells and
the operands in its order, at its types, and gives the model's lines.
-/

namespace Lachesis.Front

def us16to64 : List String := ["u16", "u32", "u64", "s16", "s32", "s64"]
def i16to64 : List String := ["b16", "b32", "b64"] ++ us16to64

/-- A register computation `o`: a destination of type `dt`, then sources of types `sts`, in order. -/
def alu (o : AluOp) (dt : PTX.Ty) (sts : List PTX.Ty) : Form := do
  let d ← dst dt
  pure (.ins [.alu o d (← sts.mapM src)])

/-- `.ftz` where the instruction's line at type `t` spells it: every floating-point line spells it at `.f32` and the
`.f16` forms, none at `.f64` or the `.bf16` forms (`add` S:11613–11620, S:13595–13599; `abs`, `neg` S:12291–12292,
S:12345–12346; `div` S:12193–12196; `min` S:12398–12400). Elsewhere it is left unread, failing the statement
(`done`). -/
def ftzOn (t : PTX.Ty) : R Bool :=
  match t with
  | .f f _ => if f == Float.f32 || f == Float.f16 then flag "ftz" else pure false
  | _ => pure false

/-- The four IEEE rounding modifiers (S:11644–11661, S:20049–20060). -/
def rnds : List (String × Float.Mode) := [("rn", .rn), ("rz", .rz), ("rm", .rm), ("rp", .rp)]

/-- The floating-point lines of `add` and `mul` (S:11613–11620, S:11841–11843, S:13595–13599, S:13820–13824), each type
with the rounding modifiers it spells and whether it takes `.sat`. -/
def fltLines : List (String × List (String × Float.Mode) × Bool) :=
  [("f32", rnds, true), ("f32x2", rnds, false), ("f64", rnds, false), ("f16", [("rn", .rn)], true),
   ("f16x2", [("rn", .rn)], true), ("bf16", [("rn", .rn)], false), ("bf16x2", [("rn", .rn)], false)]

/-- The half-precision source types of the mixed-precision `add`, `sub` and `fma` (S:14669–14675, S:14764–14769,
S:14858–14861). -/
def halfs : List (String × Float.Fmt) := [("f16", Float.f16), ("bf16", Float.bf16)]

/-- A mixed-precision computation `o` in mode `m` (S:14637–14935): an `.f32` destination `d`, sources but the last in
the half-precision format `e`, and an `.f32` source `c`. Each half-precision source is converted exactly to `.f32` in a
fresh register (`AluOp.fcvt` in `.rn`), as `cvt.f32` does (S:20045–20048; `Tests/Float.lean`'s `widen_exact`), a NaN to
any NaN, as in `cvt.f32.bf16` (S:20141). Then `o` is the `.f32` computation, with `.sat`: "d = convert(a) + c"
(S:14691), "convert(a) * convert(b) + c" (S:14876). The forms spell no `.ftz` (S:14669, S:14764, S:14858). -/
def mixed (o : Float.Arith) (e : Float.Fmt) (m : Float.Mode) : Form := do
  let sat ← flag "sat"
  let d ← dst (.f Float.f32 1)
  let ws ← (List.replicate (o.arity - 1) ()).mapM fun _ => do pure (← src (.f e 1), ← freshReg)
  let c ← src (.f Float.f32 1)
  pure (.ins (ws.map (fun (a, r) => .alu (.fcvt (.flt e) Float.f32 1 1 .rn false false false) r [a]) ++
    [.alu (.flt o Float.f32 1 m false sat) d (ws.map (Src.reg ·.2) ++ [c])]))

/-- `add`, `sub` or `mul` on the floating-point type `t` spelled `s`: each element rounded once in the mode its `.rnd`
names, with `.ftz` and `.sat` where its line takes them (`AluOp.flt`). `add` and `sub` `.f32.{f16,bf16}` take `a` in
half precision (`mixed`, S:14669, S:14764); PTX spells no such `mul` (S:14944–14947). The packed mixed forms (sm_107f)
leave qualifiers unread (S:14671–14673, S:14765–14767, S:14944–14947).

Departure from PTX (premise, looser): D-UNF. An `add`, `sub` or `mul` without a rounding modifier is read as its `.rn`
form computed alone, where PTX lets the optimizer fuse it: it "defaults to round-to-nearest-even and may be optimized
aggressively by the code optimizer. In particular, mul/add sequences with no rounding modifiers may be optimized to use
fused-multiply-add instructions on the target device" (S:11662–11667). Every verdict holds of the unfused program. The
premise is that the compiled program keeps the operations separate. Each such operation is counted and reported with a
warning (`Warned.unfused`). PTX: S:11662–11667, S:11776–11781, S:11892–11897, S:13638–13643, S:13748–13753,
S:13859–13864, S:14720–14725, S:14814–14819. Basis: PTX's stated default. The contraction witnesses and
compiler-specific evidence are in `SURFACE.md` (D-UNF). -/
def fltBin (o : Float.Arith) (s : String) (t : PTX.Ty) : Form := do
  let some (_, rnds, satOk) := fltLines.find? (·.1 == s) | throw s!"{s}: no floating-point line"
  let .f fm k := t | throw s!"{s}: not a floating-point type"
  let half ← if s == "f32" && !(o matches .mul) then one halfs else pure none
  let md ← match ← one rnds with
    | some md => pure md
    | none => do modifyThe DState fun st => { st with warned.unfused := st.warned.unfused + 1 }; pure .rn
  if let some e := half then return ← mixed o e md
  let ftz ← ftzOn t
  let sat ← if satOk then flag "sat" else pure false
  alu (.flt o fm k md ftz sat) t [t, t]

/-- `add.type d, a, b` (S:9400–9407; `.sat` and the packed integer types not read) and `sub.type d, a, b` (S:9393–9564;
`.sat` not read): `o` (`a + b`, `a - b`) at the type's width; on a floating-point type, `fltBin` with `f`. -/
def addSub (o : Nat → AluOp) (f : Float.Arith) : Form := do
  let (s, t) ← tyNamed (us16to64 ++ fltLines.map (·.1))
  if t.int then alu (o t.width) t [t, t] else fltBin f s t

/-- `mul.mode.type d, a, b` (S:9565–9574): `.lo` the low half of the product, `.hi` the high half, `.wide` the whole
product of 16- or 32-bit sources, `d` twice as wide (S:9586–9589); on a floating-point type, `fltBin`. -/
def mul : Form := do
  let (s, t) ← tyNamed (us16to64 ++ fltLines.map (·.1))
  if !t.int then return ← fltBin .mul s t
  match ← need "mode" [("lo", "lo"), ("hi", "hi"), ("wide", "wide")] with
  | "lo" => alu (.mulLo t.width) t [t, t]
  | "hi" => alu (.mulHi t.width t.signed) t [t, t]
  | _ => do
    if t.width == 64 then throw "not covered: mul.wide.{u64,s64}"
    alu (.mulWide t.width t.signed) (t.at (2 * t.width)) [t, t]

/-- `mad.mode.type d, a, b, c` (S:9615–9627): `.lo` the low half of `a·b` plus `c`; `.wide` the whole product of 16- or
32-bit sources plus `c`, `c` and `d` twice as wide (S:9640–9673). `.hi`, `mad.hi.sat.s32` included, is refused by name
(`SURFACE.md`, Refusals by name). -/
def mad : Form := do
  refuseQ (· == "hi") "mad.hi (S:9623-9626)"
  let t ← ty us16to64
  if ← need "mode" [("lo", false), ("wide", true)] then
    if t.width == 64 then throw "not covered: mad.wide.{u64,s64}"
    let wide := t.at (2 * t.width)
    alu (.madWide t.width t.signed) wide [t, t, wide]
  else alu (.madLo t.width) t [t, t, t]

/-- `1.0` in format `f` (FloatLib's). -/
def oneIn (f : Float.Fmt) : Nat := (FloatLib.Floats.Formats.BinaryInterchange.Model.posOne f.toFloatFormat).toNatBits

/-! ## Moves and conversions -/

/-- `mov.type d, a` (S:16997–17081): a copy (`AluOp.mov`) of a register, a literal, a variable's address (S:17023–17030)
or a launched special register. One `varying` lists reads as any value of the type's width (D-ENV for `%envreg`).
`mov.b{32,64,128} d, {a, b}` packs two halves (`AluOp.pack`); `mov.b{32,64,128} {d0, d1}, a` unpacks one
(`Instr.unpack`, S:17082–17166), a sink `_` element going to a fresh register. -/
def mov : Form := do
  let (s, t) ← tyNamed ["pred", "b16", "b32", "b64", "b128", "u16", "u32", "u64", "s16", "s32", "s64", "f32", "f64"]
  let dO ← next
  let aO ← next
  if ((dO matches .vec [_, _]) || (aO matches .vec [_, _])) && (!s.startsWith "b" || t.width < 32) then
    throw "a pack's or unpack's type is .b32, .b64 or .b128"
  let half := PTX.Ty.b (t.width / 2)
  match dO, aO with
  | .vec [x, y], a =>
    pure (.ins [.unpack (t.width / 2) [← dstOf half.kind x, ← dstOf half.kind y] (← srcOf t a)])
  | d, .vec [x, y] =>
    let d ← dstOf t.kind d
    pure (.ins [.alu (.pack (t.width / 2)) d [← srcOf half x, ← srcOf half y]])
  | d, a =>
    if t.width == 128 then throw "mov.b128 not in the layer"
    if let .word n := a then
      -- a special register read at its own width: 32 bits where the launch fixes it, as `varying` gives the others
      -- (ptxas: "Arguments mismatch"; the legacy 16-bit `mov` of `%tid`, S:46623–46625, is not read)
      if let some w := varying.lookup n then
        if w != t.width then throw s!"{n} is read at {w} bits"
        return .ins [.havoc t.width (← dstOf t.kind d) []]
      if ((← read).sreg n).isSome && t.width != 32 then throw s!"{n} is read at 32 bits"
    let d ← dstOf t.kind d
    pure (.ins [.alu .mov d [← srcS t a]])

/-- The types `cvt`'s syntax spells that the reader knows (S:19623–19680): another, a bit-size type or `.pred`, is
ill-formed. -/
def cvtTys : List String :=
  ["u8", "u16", "u32", "u64", "s8", "s16", "s32", "s64", "f16", "bf16", "f32", "f64", "f16x2", "bf16x2", "tf32",
   "e4m3x2", "e5m2x2"]

/-- `cvt{.frnd|.irnd}{.ftz}{.sat}{.satfinite}.dtype.atype d, a`, and `cvt.frnd{.satfinite}.f16x2.f32 d, a, b` with the
other packed destinations (S:19615–20436), in registers of the types' width or, for an integer or bit-size type, wider
(S:8053–8067):
* between integer types, without a modifier, the source's bits sign-extended or truncated, a signed destination narrower
  than its register sign-extended to it (`AluOp.cvt`, S:6441–6445);
* to a floating-point type, element by element in the mode its rounding modifier names, or `.rn` where none is given and
  no precision is lost (S:20045–20048), with `.ftz`, `.sat` and `.satfinite` (`AluOp.fcvt`); the two-source pack puts
  `a` high, `b` low (S:19690–19693);
* from a floating-point type to an integer one, any value of the register's width (`Instr.havoc`, D-FL).

Refused by name: an integer rounding modifier between floating-point types of one size, a rounding to an integral value
(`cvt.rni.f32.f32`, S:19974–19994), which the float layer does not compute. Not covered: an integer rounding modifier to
a floating-point type from an integer or from another size, which is illegal (S:19974–19976), and a modifier between
integer types. -/
def cvt : Form := do
  -- one rounding modifier, of either kind (`.frnd`, its mode; `.irnd`, none; S:19623–19624)
  let rd : Option (Option Float.Mode) ← one (rnds.map (fun (s, m) => (s, some m)) ++ ["rni", "rzi", "rmi", "rpi"].map fun s => (s, none))
  let (dn, dt) ← tyNamed (PTX.types.map (·.1))
  let (sn, st) ← tyNamed (PTX.types.map (·.1))
  if let some s := [dn, sn].find? (!cvtTys.contains ·) then
    refuse s!"ill-formed: cvt.{s}, a type its syntax does not spell (S:19676-19678)"
  let dO ← next
  let aO ← next
  let bO ← next?
  let f32 := fun (t : PTX.Ty) => t.shape == some (Float.f32, 1)
  -- `.satfinite` in the narrowing forms from `.f32` (or `.f16x2`) to 16 bits or fewer, required to the 8-bit pairs
  -- (S:19626–19640); `.ftz` and `.sat` only in the one-source form without it (S:19623–19624), `.ftz` beside an
  -- `.f32` (S:20086–20089), `.sat` to an integer or to `.f16`, `.f32`, `.f64` (S:20034, S:20106–20107)
  let sf ← if dt.shape.any (·.1.bits == 8) then need "satfinite (S:19637)" [("satfinite", true)]
    else if dt.shape.any (·.1.bits == 16) && (f32 st || st.shape == some (Float.f16, 2)) then flag "satfinite"
    else pure false
  let gen := bO.isNone && !sf
  let ftz ← if gen && (f32 dt || f32 st) then flag "ftz" else pure false
  let sat ← if gen && (dt.int || [Float.f16, Float.f32, Float.f64].any fun f => dt.shape == some (f, 1)) then flag "sat"
    else pure false
  let rw ← regWidth dt [dO]
  let d ← dstOf (if dt.int then .bits rw else dt.kind) dO
  let srcT := fun (o : Opd) => do
    match ← regBits o with
    | some w => if st.int && st.width ≤ w then srcS (st.at w) o else srcS st o
    | none => srcS st o
  let a ← srcT aO
  let mods := rd.isSome || ftz || sat || sf
  match dt.shape, st.shape, bO with
  | none, some _, none => pure (.ins [.havoc rw d [a]])
  | none, none, none =>
    if mods then throw "cvt not in the layer"
    let (dw, sw, sg) := (dt.width, st.width, st.signed)
    let o := if dt.signed && dw != rw then AluOp.cvt rw (min dw sw) (sg || dw ≤ sw) else .cvt dw sw sg
    pure (.ins [.alu o d [a]])
  | some (f, k), src, b? =>
    let (g, k', n, exact) ← match src, b? with
      | some (e, k'), none => pure (CvtSrc.flt e, k', 1, decide (e.expWidth ≤ f.expWidth ∧ e.fracWidth ≤ f.fracWidth))
      | none, none => pure (.int st.width st.signed, 1, 1, false)
      | some (e, 1), some _ => if k == 2 then pure (.flt e, 1, 2, false) else throw "cvt not in the layer"
      | _, _ => throw "cvt not in the layer"
    if k != k' * n then throw "cvt not in the layer"
    if k == 2 && !(rd matches some (some .rn) | some (some .rz)) then throw "a pair's conversion is .rn or .rz (S:19627, S:19631, S:19637, S:19674)"
    let m ← match rd with
      | some (some m) => pure m
      | none => if exact then pure Float.Mode.rn else throw "cvt not in the layer"
      | some none =>
        unless st.shape.isSome && dt.width == st.width do throw "cvt not in the layer"
        refuse "cvt.{rni,rzi,rmi,rpi} between floating-point types of one size (rounding to an integral value, which the float layer does not compute; S:19974-19994)"
    let srcs ← match b? with | some b => do pure [a, ← srcT b] | none => pure [a]
    pure (.ins [.alu (.fcvt g f n k' m ftz sat sf) d srcs])
  | _, _, _ => throw "cvt not in the layer"

/-- The state space an address form's qualifier names (`cvta`, `isspacep`), with its generic window as the executing CTA
reads it (`genericWindow`): where the window begins in the space and in the generic space, and its size. `.shared` is
`.shared::cta` (S:19487, S:19572–19573); `.param` is `.param::entry` (S:19480–19481, S:19575). `.global` has no window:
the generic addresses outside the windows are its own (S:5657–5658). `.shared::cta`'s window is the executing CTA's part
of the cluster's (`Src.shared`; S:3285–3286), `.shared::cluster`'s the cluster's. -/
def spaceWindow : R (Space × Option (Src Reg × Src Reg × Nat)) := do
  let n := (← read).cluster
  let (s, own) ← need "state space" [("global", (Space.global, false)), ("shared", (.shared, true)),
    ("shared::cta", (.shared, true)), ("shared::cluster", (.shared, false)), ("param", (.param, false)),
    ("param::entry", (.param, false)), ("local", (.local, false))]
  pure (s, (genericWindow (if own then 1 else n) s).map fun (b, z) =>
    if own then (Src.shared 0, Src.shared b, z) else (.imm 0, .imm b, z))

/-- `cvta.space.size d, a` and `cvta.to.space.size d, a` (S:19528–19614): for `.global` the identity, a `mov`; for the
other spaces, at 64 bits, `a`'s offset in its space at the same offset in the space's generic window (`spaceWindow`;
S:5658–5661), and `.to` the reverse. An operand outside the window or space, where PTX leaves the result undefined
(S:19565–19577), gives the address `2^31` past the result's start, which names nothing. A variable operand is taken only
without `.to`, in the space named. Refused by name: a 32-bit conversion of a `.shared`, `.param` or `.local` address, as
a generic address has the module's address size, 64 (S:48416–48426, `decodeKernelText`), and the front end's windows lie
past 2^32 (`sharedGeneric`). -/
def cvta : Form := do
  let toS ← flag "to"
  let (want, win) ← spaceWindow
  let t ← ty ["u32", "u64"]
  let dO ← next
  let aO ← next
  let sym := match aO with | .word s | .sum s _ => some s | _ => none
  if let some s := sym then
    if let some (.var v) := (← read).name s then
        if toS then throw "cvta.to takes a register operand, not a symbol (S:19546)"
        if v.space != want then throw s!"cvta space mismatch on {v.name} (S:19560-19576)"
  match win with
  | none => do pure (.ins [.alu .mov (← dstOf t.kind dO) [← srcOf t aO]])
  | some (space, generic, size) =>
    if t.width != 64 then
      refuse "a 32-bit cvta of a .shared, .param or .local address (the module's address size is 64, S:48416-48426)"
    let a ← srcOf t aO
    let (o, p) := if toS then (generic, space) else (space, generic)
    let (off, inside, res) := (← freshReg, ← freshReg, ← freshReg)
    pure (.ins [.alu (.sub 64) off [a, o], .alu (.setp .lt 64 false) inside [.reg off, .imm size],
      .alu .selp res [.reg off, .imm (2 ^ 31), .reg inside], .alu (.add 64) (← dstOf t.kind dO) [.reg res, p]])

/-- `isspacep.space p, a` (S:19469–19477): whether the generic address `a` lies in the space's window (`spaceWindow`;
D-BASE, at `sharedGeneric`), for `.shared{::cta}` the executing CTA's part of the cluster's (S:19487, S:19491–19493).
`a` is a 64-bit register; a literal or a variable is not covered. Refused by name: a 32-bit address, which PTX allows
(S:19476–19477), since the module's address size is 64 (S:48416–48426); `.const`, whose window the front end does not
place, and so `.global`, whose window is the generic space less the `.const`, `.local` and `.shared` ones (S:5657–5660);
and `.param{::entry}`, which none of the production kernels studied asks. -/
def isspacep : Form := do
  refuseQ (["param", "param::entry", "const"].contains ·) "isspacep .param or .const (S:19471)"
  let (_, some (_, base, size)) ← spaceWindow | refuse "isspacep .global (S:19471)"
  let p ← dst .pred
  let .word r ← next | throw "isspacep: an address register expected"
  let (a, k) ← regNamed (fun k => k == (PTX.Ty.u 64).kind || k == (PTX.Ty.u 32).kind) r
  if k != (PTX.Ty.u 64).kind then
    refuse "isspacep of a .u32 address (S:19476-19477; the module's address size is 64, S:48416-48426)"
  let off ← freshReg
  pure (.ins [.alu (.sub 64) off [.reg a, base], .alu (.setp .lt 64 false) p [.reg off, .imm size]])

/-! ## Integer and bit computations -/

/-- `div.type d, a, b` and `rem.type d, a, b` (S:9886–9964, S:12193–12200): `AluOp.div`, `rem` (D-REM); `div.rnd{.ftz}`
on a floating-point type rounded once (`AluOp.flt`); `div.approx.f32` and `div.full.f32` a result within PTX's stated
error, 2 ulp (`Instr.approx`, `Model/Approx.lean`; S:12210–12219). -/
def divRem (rem : Bool) : Form := do
  if rem then
    let t ← ty us16to64
    return ← alu (.rem t.width t.signed) t [t, t]
  if let some which := (← oneOf ["approx", "full"]) then
    let ftz ← flag "ftz"
    let t ← ty ["f32"]
    let d ← dst t
    return .ins [.approx (.div (which == "full")) ftz d [← src t, ← src t]]
  match ← one rnds with
  | some m =>
    let t ← ty ["f32", "f64"]
    let ftz ← ftzOn t
    let .f f k := t | throw "div not in the layer"
    alu (.flt .div f k m ftz false) t [t, t]   -- `div` takes no `.sat` (S:12193–12196; ptxas rejects it)
  | none =>
    let t ← ty us16to64
    alu (.div t.width t.signed) t [t, t]

/-- `neg.type d, a` and `abs.type d, a` (S:10002–10064, S:12283–12389, S:14055–14058, S:14122–14125): `neg` on a signed
integer type (`AluOp.neg`); on a floating-point type, each half of `.f16x2` and `.bf16x2` (S:14064–14066,
S:14131–14133), exactly, with `.ftz` (`AluOp.flt`). -/
def negAbs (isNeg : Bool) : Form := do
  let t ← ty (["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"] ++ if isNeg then ["s16", "s32", "s64"] else [])
  let ftz ← ftzOn t
  match t with
  | .s w => alu (.neg w) t [t]
  | .f f k => alu (.flt (if isNeg then .neg else .abs) f k .rn ftz false) t [t]
  | _ => throw "neg not in the layer"

/-- Four products of corresponding bytes, accumulated modulo 2^32
(PTX ISA 9.5 §9.7.1.24). Each input has its own signedness. Sign
extension by bfe followed by mad.lo gives the same low word for a
negative multiplier. Only the last product updates the destination. -/
def dp4a : Form := do
  let ta ← ty ["s32", "u32"]
  let tb ← ty ["s32", "u32"]
  let tc := if ta.signed || tb.signed then PTX.Ty.s 32 else .u 32
  let d ← dst tc
  let (a, b, c) := (← src ta, ← src tb, ← src tc)
  let (x, y, t) := (← freshReg, ← freshReg, ← freshReg)
  let lines := (List.range 4).flatMap fun i =>
    [Instr.alu (.bfe 32 ta.signed) x [a, .imm (8*i), .imm 8],
     Instr.alu (.bfe 32 tb.signed) y [b, .imm (8*i), .imm 8],
     Instr.alu (.madLo 32) (if i = 3 then d else t) [.reg x, .reg y, if i = 0 then c else .reg t]]
  pure (.ins lines)

/-- Apply a binary scalar computation independently to two 16-bit elements.
Both results must fit in 16 bits. All inputs are captured before writing the
destination, which may alias either source. The final multiply-add packs
the two elements without sign extending either of them. -/
def packedBinary16 (o : AluOp) (d : Reg) (a b : Src Reg) : Form := do
  let (a0, b0, a1, b1) := (← freshReg, ← freshReg, ← freshReg, ← freshReg)
  let (lo, hi) := (← freshReg, ← freshReg)
  pure (.ins [
    .alu (.cvt 16 32 false) a0 [a], .alu (.cvt 16 32 false) b0 [b],
    .alu (.shr 32 false) a1 [a, .imm 16], .alu (.shr 32 false) b1 [b, .imm 16],
    .alu o lo [.reg a0, .reg b0], .alu o hi [.reg a1, .reg b1],
    .alu (.madLo 32) d [.reg hi, .imm 65536, .reg lo]])

/-- `min` and `max` (S:10065–10250, S:12390–12654, S:14181–14414). On an integer type, at its width, signed when the
type is (`AluOp.min`, `max`); `.relu.s32` then clamps a negative result to 0 (S:10074, S:10127, S:10166, S:10219). On a
floating-point type, with `.ftz` and `.NaN`, of two sources or, at `.f32`, three (`Float.Arith.pick`). `.xorsign.abs` of
two sources (S:12398, S:12530, S:14305–14308) is as PTX's text gives it (S:12544–12551, S:12585–12603, S:14338–14353):
the pick of the sources' absolute values (`Float.Arith.abs`), each element's sign bit then flipped where the sources'
signs differ. A pick of two NaNs is any NaN, still any NaN after the flip, so a NaN result's modifiers are ignored, as
S:12551 says. The packed semantics block tests `fA[i]` where the text and the scalar blocks test the result (S:14373,
against S:12551, S:12601, S:14352); the model follows the text, an open corner. Refused by name: `.xorsign` with `.NaN`,
whose canonical NaN (S:12538) the flip would change. -/
def minMax (isMax : Bool) : Form := do
  if let some sg ← one [("s16x2", true), ("u16x2", false)] then
    let o := if isMax then AluOp.max 16 sg else .min 16 sg
    return ← packedBinary16 o (← dst (.b 32)) (← src (.b 32)) (← src (.b 32))
  let t ← ty (us16to64 ++ ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"])
  if t.int then
    let o := if isMax then AluOp.max t.width t.signed else .min t.width t.signed
    let relu ← if t == .s 32 then flag "relu" else pure false
    if !relu then return ← alu o t [t, t]
    let d ← dst t
    let r ← freshReg
    return .ins [.alu o r [← src t, ← src t], .alu (.max t.width t.signed) d [.reg r, .imm 0]]
  let .f f k := t | throw "min/max not in the layer"
  let ftz ← ftzOn t
  let nan ← if f == Float.f64 then pure false else flag "NaN"   -- `min.f64` spells no `.NaN` (S:12400)
  let xorsign ← if f == Float.f64 then pure false else flag "xorsign"   -- nor `.xorsign` (S:12400, S:12532)
  if xorsign then
    need "abs (S:12548)" [("abs", ())]
    if nan then refuse "min or max .xorsign.abs with .NaN (S:12538, S:12551)"
    let (d, a, b) := (← dst t, ← src t, ← src t)
    let (x, y, m, s, sm) := (← freshReg, ← freshReg, ← freshReg, ← freshReg, ← freshReg)
    let signs := (List.range k).foldl (fun acc i => acc + f.sign true * 2 ^ (i * f.bits)) 0
    let abs := AluOp.flt .abs f k .rn ftz false
    return .ins [.alu abs x [a], .alu abs y [b], .alu (.flt (.pick isMax false 2) f k .rn ftz false) m [.reg x, .reg y],
      .alu (.xor t.width) s [a, b], .alu (.and t.width) sm [.reg s, .imm signs], .alu (.xor t.width) d [.reg m, .reg sm]]
  let d ← dst t
  let a ← src t
  let b ← src t
  let c ← (← next?).mapM (srcOf t)
  if c.isSome && !(f == Float.f32 && k == 1) then throw "a third min or max source only at .f32 (S:12399, S:12531)"
  pure (.ins [.alu (.flt (.pick isMax nan (2 + c.toList.length)) f k .rn ftz false) d ([a, b] ++ c.toList)])

/-- `fma.rnd{.ftz}{.sat}.type d, a, b, c` (S:11948–12058, S:13919–14046), rounded once (`AluOp.flt`), and
`fma.rnd{.sat}.f32.{f16,bf16} d, a, b, c`, `a` and `b` in half precision (`mixed`); the rounding modifier is required
("no default", S:14888). The packed mixed form (sm_107f) leaves qualifiers unread (S:14859). -/
def fma : Form := do
  let (s, t) ← tyNamed (fltLines.map (·.1))
  let some (_, rs, satOk) := fltLines.find? (·.1 == s) | throw "fma not in the layer"
  let .f f k := t | throw "fma not in the layer"
  let m ← need "rounding modifier" rs
  if s == "f32" then
    if let some e ← one halfs then return ← mixed .fma e m
  let ftz ← ftzOn t
  let sat ← if satOk then flag "sat" else pure false
  alu (.flt .fma f k m ftz sat) t [t, t, t]

/-- `rcp`, `sqrt`, `rsqrt`, `ex2`, `lg2` and `tanh` (S:12655–13140, S:13327–13542, S:14423–14425, S:14516–14520), in
their syntax's forms. An `.approx` `.f32` gives a result within PTX's stated error (`Instr.approx`,
`Model/Approx.lean`), another type any value of its width (D-FL, `Instr.havoc`); `rcp.rnd` the division of one and
`sqrt.rnd` the root, rounded once (`AluOp.flt`). `tanh` has no `.ftz` form (S:13498, S:14423–14425), so a subnormal
source is read as itself, as PTX supports (S:13542). -/
def approxUn (name : String) (g : Float.Fn) : Form := do
  let ap ← flag "approx"
  let m ← if ap then pure none else one rnds
  let ftz ← flag "ftz"
  let (s, t) ← tyNamed (match g with
    | .ex2 => ["f32", "f16", "bf16"]
    | .tanh => ["f32", "f16", "f16x2", "bf16", "bf16x2"]
    | _ => ["f32", "f64"])
  let (approxOk, exact) : Bool × Option Float.Arith := match g with
    | .rcp => (s == "f32" || s == "f64" && ftz, some .div)
    | .sqrt => (s == "f32", some .sqrt)
    | .rsqrt => (true, none)
    | .ex2 => (s == "f32" || s == "f16" && !ftz || s == "bf16" && ftz, none)
    | .lg2 => (s == "f32", none)
    | .tanh => (!ftz, none)
    | .div _ => (false, none)
  let rounded := if s == "f32" || s == "f64" && !ftz then Prod.mk <$> m <*> exact else none
  unless ap && approxOk || rounded.isSome do throw s!"{name} outside its syntax's forms"
  let .f f _ := t | throw s!"{name} not in the layer"
  let d ← dst t
  let a ← src t
  match rounded with
  | none => pure (.ins [if f == Float.f32 then .approx g ftz d [a] else .havoc t.width d [a]])
  | some (md, o) =>
    pure (.ins [.alu (.flt o f 1 md ftz false) d (if o matches .div then [.imm (oneIn f), a] else [a])])

/-- `sin.approx{.ftz}.f32 d, a` and `cos.approx{.ftz}.f32 d, a` (S:13149, S:13242): any 32-bit value (D-FL,
`Instr.havoc`), which `.ftz` does not narrow. -/
def havocUn : Form := do
  need "approx" [("approx", ())]
  ignore ["ftz"] "any value either way (D-FL)"
  let t ← ty ["f32"]
  let d ← dst t
  pure (.ins [.havoc t.width d [← src t]])

/-- `copysign.{f32,f64} d, a, b` (S:11575–11603): `a`'s sign bit into `b`'s value (`AluOp.bfi`). -/
def copysign : Form := do
  let t ← ty ["f32", "f64"]
  let d ← dst t
  let a ← src t
  let b ← src t
  pure (.ins [.alu (.bfi t.width) d [b, a, .imm 0, .imm (t.width - 1)]])

/-- `and`, `or`, `xor`, `not` on `.pred`, `.b16`, `.b32`, `.b64` (S:16162–16321), `.pred` the 1-bit type. -/
def logic (o : Nat → AluOp) (n : Nat) : Form := do
  let t ← ty ["pred", "b16", "b32", "b64"]
  alu (o t.width) t (.replicate n t)

/-- `shl.{b16,b32,b64}`, `shr.{b,u,s}{16,32,64}` (S:16689–16772): the count a `.u32` (`AluOp.shl`, `shr`). -/
def shift (right : Bool) : Form := do
  let t ← ty (if right then i16to64 else ["b16", "b32", "b64"])
  alu (if right then .shr t.width t.signed else .shl t.width) t [t, .u 32]

/-- `selp.type d, a, b, c` (S:15785–15807): `c ? a : b` (`AluOp.selp`). -/
def selp : Form := do
  let t ← ty (i16to64 ++ ["f32", "f64"])
  alu .selp t [t, t, .pred]

/-- The comparison operators (S:7769–7935): on an integer type `eq ne lt le gt ge` (`intCmps`) and, unsigned only,
`lo ls hi hs`, the unsigned `lt le gt ge` (`unsCmps`, Table 22); on a floating-point type the relations of Tables
23–25 (`fltCmps`): the six ordered ones, each unordered `u` form its ordered counterpart also holding where either
operand is NaN (S:7880–7883), and `num`, `nan`. -/
def intCmps : List (String × Cmp) := [("eq", .eq), ("ne", .ne), ("lt", .lt), ("le", .le), ("gt", .gt), ("ge", .ge)]
def unsCmps : List (String × Cmp) := [("lo", .lt), ("ls", .le), ("hi", .gt), ("hs", .ge)]
def fltCmps : List (String × Float.Rel) :=
  let ord : List (String × Float.Rel) := [("eq", ⟨false, true, false, false⟩), ("ne", ⟨true, false, true, false⟩),
    ("lt", ⟨true, false, false, false⟩), ("le", ⟨true, true, false, false⟩), ("gt", ⟨false, false, true, false⟩),
    ("ge", ⟨false, true, true, false⟩)]
  ord ++ ord.map (fun (s, r) => (s ++ "u", { r with un := true })) ++
    [("num", ⟨true, true, true, false⟩), ("nan", ⟨false, false, false, true⟩)]

/-- A comparison's register computation (`setp`, `set`): integer or floating-point, `t` the value where it holds. -/
def cmpOp (c : String) (ftz : Bool) (t : PTX.Ty) (v : Nat) : R AluOp := do
  let op : Option AluOp := match t with
    | .f f 1 => (fltCmps.lookup c).map fun r => .fsetp r f ftz v
    | _ => do
      guard (t.int && !ftz)
      let k ← intCmps.lookup c <|> (if t.signed then none else unsCmps.lookup c)
      guard (!(t matches .b _) || k == .eq || k == .ne)
      pure (.setp k t.width t.signed)
  let some op := op | throw "setp not in the layer"
  pure op

/-- `.CmpOp{.ftz}` of two sources of type `st` into `d` (`setp`, `set`). On an integer type, `AluOp.setp`, `lo ls hi hs`
the unsigned `lt le gt ge` (S:7773–7779), only `eq` and `ne` on a bit-size type; on a floating-point type, `AluOp.fsetp`
with the relations of Tables 24 and 25 (S:7847–7935), giving `v` where it holds. A single-destination scalar
`setp` may combine the comparison with a predicate (S:15707–15711). Only
the last instruction writes the destination, even for `p, a, b, !p`. -/
def compare (st : PTX.Ty) (v : Nat) (d : R Reg) (predicate : Bool := false) : Form := do
  let c ← need "comparison" cmps
  let combine ← one [("and", AluOp.and 1), ("or", .or 1), ("xor", .xor 1)]
  if combine.isSome && !predicate then refuse "set .BoolOp (S:15569)"
  let ftz ← ftzOn st
  let p ← d
  let a ← src st
  let b ← src st
  if let .f f 2 := st then
    -- S:15904–15906. For integer destinations the true result occupies all
    -- 16 bits of its lane, also for BF16 (PTX 9.5 §9.7.8.1, checked on SM90).
    let o ← cmpOp c ftz (.f f 1) 65535
    return ← packedBinary16 o p a b
  let o ← cmpOp c ftz st v
  let some comb := combine | return .ins [.alu o p [a, b]]
  let (q, neg) ← predSrc
  let t ← freshReg
  let cmp := Instr.alu o t [a, b]
  if !neg then return .ins [cmp, .alu comb p [.reg t, q]]
  let u ← freshReg
  pure (.ins [cmp, .alu (.xor 1) u [q, .imm 1], .alu comb p [.reg t, .reg u]])
where
  cmps : List (String × String) := ((intCmps ++ unsCmps).map (·.1) ++ fltCmps.map (·.1)).eraseDups.map fun s => (s, s)

/-- `setp.CmpOp{.ftz}.type p, a, b` (S:15697–15784, S:16047–16050): `compare` into a predicate. A scalar
second destination `p|q` stays refused (S:15706–15707). Packed forms require the pair. -/
def setp : Form := do
  let t ← ty (i16to64 ++ ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"])
  if let .f f 2 := t then
    -- PTX ISA §9.7.8.2: p and q are two comparisons, not complements.
    -- Refuse guards since the first predicate may itself guard the second write.
    if (← read).guarded then refuse "guarded packed setp"
    let rel ← need "comparison" fltCmps
    let ftz ← ftzOn t
    let .pipe p q ← next | throw "packed setp requires two predicates"
    let (lo, hi) := (← dstOf .pred p, ← dstOf .pred q)
    let (a, b) := (← src t, ← src t)
    let (x, y) := (← freshReg, ← freshReg)
    let cmp := AluOp.fsetp rel f ftz 1
    return .ins [
      .alu (.cvt 16 32 false) x [a], .alu (.cvt 16 32 false) y [b],
      .alu cmp lo [.reg x, .reg y],
      .alu (.shr 32 false) x [a, .imm 16], .alu (.shr 32 false) y [b, .imm 16],
      .alu cmp hi [.reg x, .reg y]]
  compare t 1 (predicate := true) do
    let dO ← next
    if dO matches .pipe .. then refuse "setp's second destination p|q (S:15706-15707)"
    dstOf .pred dO

/-- `set.CmpOp{.ftz}.dtype.stype d, a, b` (S:15559–15696, S:15904–15906) comparing a floating-point type: `compare` into
`d`, `1.0` to a floating-point destination, all ones to an integer one, where the comparison holds (S:15588–15590). -/
def set : Form := do
  let dt ← ty ["u32", "s32", "f32"]
  let st ← ty ["f16", "bf16", "f32", "f64", "f16x2", "bf16x2"]
  if (st matches .f _ 2) && !dt.int then
    throw "packed set requires an integer destination in this layer"
  compare st (match dt with | .f f _ => oneIn f | t => 2 ^ t.width - 1) (dst dt)

/-- `lop3.b32 d, a, b, c, immLut` (S:16367), whose predicate output, the sink `_|p` included, is refused
(S:16368–16383); `shf.{l,r}.{clamp,wrap}.b32 d, a, b, c` (S:16606–16631); and `prmt.b32 d, a, b, c` (S:17407–17440),
whose `.mode` is refused by name (`SURFACE.md`, Refusals by name): `AluOp.lop3`, `shf`, `prmt`. -/
def lop3 : Form := do
  refuseQ (["and", "or"].contains ·) "lop3.BoolOp.b32 predicate output (S:16368-16383)"
  need "type" [("b32", ())]
  alu .lop3 (.b 32) (.replicate 4 (.b 32))
def shf : Form := do
  let r ← need "direction" [("l", false), ("r", true)]
  let cl ← need "mode" [("clamp", true), ("wrap", false)]
  need "type" [("b32", ())]
  alu (.shf r cl) (.b 32) [.b 32, .b 32, .u 32]  -- `c` "the unsigned 32-bit value" (S:16615–16616)
def prmt : Form := do
  refuseQ (["f4e", "b4e", "rc8", "ecl", "ecr", "rc16"].contains ·) "prmt's .mode (S:17413-17415)"
  need "type" [("b32", ())]; alu .prmt (.b 32) [.b 32, .b 32, .b 32]

/-- `bfe.{u,s}{32,64} d, a, b, c` and `bfi.b{32,64} d, f, b, c, d` (S:10486–10601): the field's position and length
`.u32`s (`AluOp.bfe`, `bfi`). -/
def bfe : Form := do
  let t ← ty ["u32", "u64", "s32", "s64"]
  alu (.bfe t.width t.signed) t [t, .u 32, .u 32]
def bfi : Form := do
  let t ← ty ["b32", "b64"]
  alu (.bfi t.width) t [t, t, .u 32, .u 32]

/-- `popc.b{32,64}` (S:10251–10286), `clz.b{32,64}` (S:10291–10330) and `brev.b{32,64}` (S:10451–10485): the operation
`o` at the type's width, a count's destination (`count`) a `.u32`. -/
def bitUn (o : Nat → AluOp) (count : Bool) : Form := do
  let t ← ty ["b32", "b64"]
  alu (o t.width) (if count then .u 32 else t) [t]

/-- `bfind{.shiftamt}.{u,s}{32,64}` (S:10335–10384): the position's destination a `.u32`. -/
def bfind : Form := do
  let sh ← flag "shiftamt"
  let t ← ty ["u32", "u64", "s32", "s64"]
  alu (.bfind t.width t.signed sh) (.u 32) [t]
end Lachesis.Front
