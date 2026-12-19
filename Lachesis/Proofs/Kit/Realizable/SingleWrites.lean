import Proofs.Kit.Realizable.Serial
import Proofs.Kit.Realizable.Front.LayoutArrays

/-!
# Footprints of independent instructions

The same reasoning applies to the old records and to the step with
rechosen inputs. A read can repeat a location, a write cannot.
-/

namespace Lachesis.Realizable.Single

open Front

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat}

def Proper {R : Type} {p : Perf} (a : Access Loc R p) : Prop :=
  a.op.writes → a.fp.Nodup

def DataFp (ls : List Loc) : Prop := ∃ w, ∀ l ∈ ls, Layout.Data w l

def Action : Ev Loc → Prop
  | .acc a => DataFp a.fp ∧ Proper a
  | .meet .. => False
  | _ => True

def Work (bs : List (Access Loc Nat .unit)) : Prop :=
  ∀ b ∈ bs, DataFp b.fp ∧ Proper b

/-- Independent and meeting records need different facts about thread
events. Their issued work satisfies the same footprint conditions. -/
structure Writes (P : Ev Loc → Prop) (r : StepOut Loc) : Prop where
  actions : ∀ x ∈ r.own.flatten, P x
  work : ∀ bs ∈ r.unit, Work bs

theorem Action.data {x : Ev Loc} (h : Action x) (l) (hl : l ∈ x.fp) : ∃ w, Layout.Data w l := by
  cases x <;> simp only [Ev.fp, List.not_mem_nil] at hl
  · obtain ⟨w,hw⟩ := h.1
    exact ⟨w,hw l hl⟩
  · exact False.elim h

theorem Writes.unitData {P : Ev Loc → Prop} {r : StepOut Loc} (h : Writes P r)
    (bs) (hb : bs ∈ r.unit) (b) (ha : b ∈ bs) (l) (hl : l ∈ b.fp) :
    ∃ w, Layout.Data w l := by
  obtain ⟨w,hw⟩ := (h.work _ hb _ ha).1
  exact ⟨w,hw _ hl⟩

theorem fixed {op : Op Empty .thread} {ls : List Loc} {w : Win} {k : Nat}
    (hp : ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Layout.Data w l) : Action (.acc ⟨ls,op⟩) :=
  ⟨⟨w,hp.2.2⟩, fun _ => hp.1⟩

private theorem unitFixed {op : Op Nat .unit} {ls : List Loc} {w : Win} {k : Nat}
    (hp : ls.Nodup ∧ ls.length = k ∧ ∀ l ∈ ls, Layout.Data w l) :
    DataFp ls ∧ Proper (⟨ls,op⟩ : Access Loc Nat .unit) :=
  ⟨⟨w,hp.2.2⟩, fun _ => hp.1⟩

theorem subcopy {ps : List (Option Nat × Nat)} :
    (ps.partition (·.1.isSome)).1.Sublist ps ∧ (ps.partition (·.1.isSome)).2.Sublist ps := by
  rw [List.partition_eq_filter_filter]
  exact ⟨List.filter_sublist, List.filter_sublist⟩

private theorem unitOf {us : List (List (Access Loc Nat .unit))} {i : AsyncOp}
    (h : ∀ bs ∈ us, Work bs) : Writes Action ⟨[us.map fun _ => .issue i],us⟩ :=
  ⟨by simp [Action],h⟩

private theorem bulkUnit (geo : Layout.Facts ℓ d) {s : TState Reg} {dw sw dst src sz ps w ad cm ls}
    (hc : (ℓ.env d c t).copies s dw sw dst src sz = some ps)
    (hd : (w, ad) ∈ (ℓ.env d c t).dests dw cm)
    (hs : (((ps.partition (·.1.isSome)).1.filterMap (·.1)).mapM
      ((ℓ.env d c t).locate sw 1)) = some ls)
    {ld lf : List Loc}
    (hw : ((ps.partition (·.1.isSome)).1.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some ld)
    (hf : ((ps.partition (·.1.isSome)).2.mapM fun p => do
      (ℓ.env d c t).locate w 1 (← ad p.2)) = some lf)
    {v : Val} {sg : Option (Access Loc Nat .unit)}
    (hg : ∀ a ∈ sg.toList, ∃ m, (ℓ.env d c t).bytes w 8 8 m = some a.fp) :
    Work ([⟨ls, .read .weak (.feed .src) v⟩, ⟨ld, .copy 0⟩] ++ sg.toList ++
      if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
  obtain ⟨nd,_,hdata⟩ := geo.bulk hc hd subcopy.1 hw
  obtain ⟨nf,_,hfdata⟩ := geo.bulk hc hd subcopy.2 hf
  intro b hb
  rw [List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hb
  rcases hb with ((rfl | rfl) | hb) | hb
  · refine ⟨⟨sw, fun l hl => ?_⟩, fun h => by cases h⟩
    obtain ⟨_,_,h⟩ := mapM_mem hs _ hl
    exact Layout.locate h
  · exact ⟨⟨w,hdata⟩, fun _ => nd⟩
  · obtain ⟨_,hl⟩ := hg b hb
    exact unitFixed (geo.bytes hl)
  · split at hb
    · simp at hb
    · obtain rfl := List.mem_singleton.mp hb
      exact ⟨⟨w,hfdata⟩,fun _ => nf⟩

private theorem onlyOwn {xs : List (Ev Loc)} (h : ∀ x ∈ xs, Action x) :
    Writes Action ⟨[xs],[]⟩ :=
  ⟨by simpa using h,by simp⟩

private theorem one {x} (h : Action x) : Writes Action ⟨[[x]],[]⟩ :=
  onlyOwn (by simpa using h)

private theorem issue {i : AsyncOp} {bs} (h : Work bs) : Writes Action ⟨[[.issue i]],[bs]⟩ :=
  ⟨by simp [Action],by simpa using h⟩

theorem silent : Writes Action ⟨[],[]⟩ := ⟨by simp,by simp⟩

/-- A `tcgen05.cp` on one CTA (`Env.sides`): each unit reads shared bytes and copies to the span. Stated for any
environment, so the kernel checks it without evaluating `cpWords` against a launch's locations. -/
private theorem tcCp_unit {env : Env Reg Loc} {s z : TState Reg} {dd sd : Src Reg} {o : Nat} {vs : List Val}
    {r : StepOut Loc} (hside : env.sides = some [.own]) (h : Instr.step env s (.tcCp dd o sd) vs = some (r,z)) :
    ∃ a us, r = ⟨[us.map fun _ => .issue (.tcCp a)],us⟩ ∧ ∀ bs ∈ us, ∃ ls cs v,
      bs = [⟨ls,.read .weak (.feed .src) v⟩,⟨cs,.copy 0⟩] ∧
      (∀ l ∈ ls, ∃ n x, env.bytes (.sp .shared) 4 4 n = some x ∧ l ∈ x) ∧ env.span a 128 8 = some cs := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,ss,hss,_,_,us,hu,rfl,_⟩ := h
  obtain rfl := Option.some.inj (hside.symm.trans hss)
  refine ⟨_,us,rfl,fun bs hb => ?_⟩
  obtain ⟨⟨c',_⟩,hz,he⟩ := mapM_mem hu bs hb
  obtain rfl : c' = .own := List.mem_singleton.mp (List.of_mem_zip hz).1
  simp only [Option.bind_some,mapM_some_self,Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨ls,hs,cs,hd,rfl⟩ := he
  refine ⟨ls,cs,_,rfl,fun l hl => ?_,hd⟩
  obtain ⟨_,hs',rfl⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨_,hx,hy⟩ := List.mem_flatten.mp hl
  obtain ⟨⟨_,_⟩,_,he⟩ := mapM_mem hs' _ hx
  exact ⟨_,_,he,hy⟩

set_option maxHeartbeats 2400000 in
theorem writes (geo : Layout.Facts ℓ d) {s z : TState Reg} {i : Instr Reg} {choice : Choice i} {r : StepOut Loc}
    (hi : independent i) (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) : Writes Action r := by
  cases i <;> try cases hi
  case mma k dst o a aT b i ms en =>
    cases hx : (ℓ.env d c t).mmaOf s k dst o a aT b i ms en with
    | none => simp [Instr.step,hx] at h
    | some x =>
      obtain ⟨ho,_,_,_,_,_,_,hr,_,hd,_,_,_,rfl,_⟩ := mmaStep_cases (ℓ.pair_none d geo.paired c t) hx h
      apply issue
      intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨⟨⟨l,o⟩,_⟩,hz,rfl⟩ := List.mem_map.mp hb
        exact ⟨Layout.mmaReads hr (l,o) (List.of_mem_zip hz).1,fun h => by cases h⟩
      · split at hb
        · simp at hb
        · obtain rfl := List.mem_singleton.mp hb
          obtain ⟨nd,_,hl⟩ := geo.mmaCells hd ho
          exact ⟨⟨_,hl⟩,fun _ => nd⟩
  case tcCp =>
    obtain ⟨_,us,rfl,hus⟩ := tcCp_unit (ℓ.sides d geo.paired c t) h
    apply unitOf
    intro bs hb
    obtain ⟨ls,cs,_,rfl,hls,hcs⟩ := hus bs hb
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · refine ⟨⟨.sp .shared,fun l hl => ?_⟩,fun h => by cases h⟩
      obtain ⟨_,_,he,hy⟩ := hls l hl
      exact (geo.bytes he).2.2 _ hy
    obtain rfl := List.mem_singleton.mp hb
    exact unitFixed (geo.span hcs le_rfl (by decide))
  all_goals try (change _ × _ at choice; obtain ⟨_,_⟩ := choice)
  all_goals
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.guard_eq_some',Option.some.injEq,Prod.mk.injEq] at h
  case ld | ldNc =>
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨⟨_,((geo.elems he).2 l (List.of_mem_zip hz).1).2.2⟩, fun hw => by cases hw⟩
  case stAsync =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,_,hm,_,_,rfl,_⟩ := h
    apply issue
    intro b hb
    rcases List.mem_append.mp hb with data | signal
    · obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp data
      exact unitFixed ((geo.elems he).2 l (List.of_mem_zip hz).1)
    · obtain rfl := List.mem_singleton.mp signal
      exact unitFixed (geo.bytes hm)
  case st =>
    obtain ⟨_,_,_,he,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨l,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact fixed ((geo.elems he).2 l (List.of_mem_zip hz).1)
  case atom =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,rfl,_⟩ := h
    exact one (fixed (geo.bytes he))
  case red =>
    obtain ⟨_,_,_,he,_,_,_,_,_,_,rfl,_⟩ := h
    apply onlyOwn
    intro x hx
    obtain ⟨⟨⟨l,_⟩,_⟩,hz,rfl⟩ := List.mem_map.mp hx
    exact fixed ((geo.elems he).2 l (List.of_mem_zip (List.of_mem_zip hz).1).1)
  case mbInit | mbInval | arrive | mbTx | test =>
    obtain ⟨_,_,_,he,_⟩ := h
    cases_type* And Exists
    subst_vars
    exact one (fixed (geo.bytes he))
  case cpBulk dw sw dst src sz mb cm g =>
    obtain ⟨_,_,_,_,ms,_,_,_,_,_,_,hc,_,hs,_,_,_,_,_,hu,rfl,_⟩ := h
    apply unitOf
    intro bs hb
    obtain ⟨⟨⟨w,ad⟩,_,_⟩,hd,ha⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ha
    obtain ⟨_,hw,_,hf,_,hg,rfl⟩ := ha
    apply bulkUnit geo hc (List.of_mem_zip hd).1 hs hw hf
    intro a h
    cases ms with
    | none =>
      simp only [Option.mapM_none,Option.pure_def,Option.some.injEq] at hg
      subst_vars
      cases h
    | some m =>
      cases g <;>
        simp only [Bool.false_eq_true,ite_false,ite_true,Option.mapM_some,Option.map_eq_map,
          Option.map_eq_some_iff,Option.bind_eq_some_iff,Option.some.injEq] at hg
      all_goals
        cases_type* And Exists
        subst_vars
        obtain rfl := List.mem_singleton.mp h
        exact ⟨_,by assumption⟩
  case tryCancel =>
    obtain ⟨_,_,_,_,_,_,_,_,_,hu,rfl,_⟩ := h
    apply unitOf
    intro bs hb
    obtain ⟨⟨⟨_,_⟩,_⟩,_,ha⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at ha
    obtain ⟨_,_,_,hw,_,_,_,hs,rfl⟩ := ha
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact unitFixed (geo.bytes hw)
    · obtain rfl := List.mem_singleton.mp hb
      exact unitFixed (geo.bytes hs)
  case cpReduce =>
    obtain ⟨_,_,_,_,_,_,ld,hw,_,_,_,hs,_,he,rfl,_⟩ := h
    apply issue
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨⟨_,(geo.bytes hs).2.2⟩, fun h => by cases h⟩
    obtain ⟨_,_,ha⟩ := mapM_mem he b hb
    obtain ⟨nd,_,hl⟩ := geo.bytes hw
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ha
    obtain rfl := Option.some.inj h
    exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩,fun _ => nd.drop.take⟩
  case cpAsync =>
    obtain ⟨_,_,_,_,_,_,ld,hd,_,_,hrd⟩ := h
    obtain ⟨nd,_,hl⟩ := geo.bytes hd
    have fill (m k : Nat) (b : Access Loc Nat .unit)
        (hb : b ∈ if m < k then [⟨ld.drop m,.write .weak 0⟩] else []) : DataFp b.fp ∧ Proper b := by
      split at hb
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_drop hx)⟩,fun _ => nd.drop⟩
      · simp at hb
    split at hrd <;> simp only [Option.bind_some,Option.some.injEq,Prod.mk.injEq,
      Option.bind_eq_some_iff,List.nil_append,List.cons_append] at hrd
    · obtain ⟨rfl,_⟩ := hrd
      apply issue
      exact fun b hb => fill _ _ b hb
    · obtain ⟨_,hs,rfl,_⟩ := hrd
      apply issue
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨_,(geo.bytes hs).2.2⟩,fun h => by cases h⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨⟨_,fun _ hx => hl _ (List.mem_of_mem_take hx)⟩,fun _ => nd.take⟩
      exact fill _ _ b hb
  case cpArrive =>
    obtain ⟨_,_,_,he,rfl,_⟩ := h
    constructor
    · intro x hx
      split at hx <;> simp at hx
      · rcases hx with rfl | rfl
        · trivial
        · exact fixed (geo.bytes he)
      · subst x; trivial
    · intro bs hb
      obtain rfl := List.mem_singleton.mp hb
      intro b hx
      obtain rfl := List.mem_singleton.mp hx
      exact unitFixed (geo.bytes he)
  case commit =>
    obtain ⟨_,_,_,_,_,_,_,hu,rfl,_⟩ := h
    apply unitOf
    intro bs hb
    obtain ⟨⟨⟨_,_⟩,_⟩,_,he⟩ := mapM_mem hu bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
    obtain ⟨_,_,_,he,rfl⟩ := he
    intro b hx
    obtain rfl := List.mem_singleton.mp hx
    exact unitFixed (geo.bytes he)
  case clcQuery =>
    obtain ⟨_,_,h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> exact silent
  case trap => cases h
  all_goals
    cases_type* And Exists
    subst_vars
    first | exact silent | (apply one; trivial)

end Lachesis.Realizable.Single
