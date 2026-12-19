import Proofs.Kit.Realizable.SingleLine
import Proofs.Kit.Realizable.SingleWrites

/-!
# Replaying an independent instruction

A completion signal is itself an RMW. Choose its value after the copy,
and after any fill, even where the address of the signal aliases data.
The failure response to a cancellation request is the zero store.
-/

namespace Lachesis.Realizable.Single

open Front

variable {d : KDecoded} {M : Mem} {ℓ : KLaunch} {c t : Nat}
  {s z : TState Reg} {r : StepOut Loc}

theorem cancel (geo : Layout.Facts ℓ d) (hm : M.Ok) {a mb cm answer ws}
    (h : Instr.step (ℓ.env d c t) s (.tryCancel a mb cm) (answer,ws) = some (r,z)) :
    ∃ choice, Accepted d M s (Instr.step (ℓ.env d c t) s (.tryCancel a mb cm) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨addr,ha,m,hm',_,hcm,_,hlen,_,hu,_⟩ := h
  let g := fun (x : (Win × (Nat → Option Nat)) × Val) => do
    let la ← (ℓ.env d c t).bytes x.1.1 16 16 (← x.1.2 addr)
    let lm ← (ℓ.env d c t).bytes x.1.1 8 8 (← x.1.2 m)
    pure ([⟨la,.write .weak 0⟩, .signal lm (.mb 0 (-16)) x.2] : List (Access Loc Nat .unit))
  obtain ⟨ws',us',hl,hu',hs⟩ := destinations (d := d) hm hlen hu g (by
    rintro ⟨w,ad⟩ _ u bs hb N hn
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨_,hx,_,hd,_,hy,_,hs,rfl⟩ := hb
    obtain ⟨nd,_,_⟩ := geo.bytes hd
    obtain ⟨nm,_,hw⟩ := geo.bytes hs
    obtain ⟨v,hv⟩ := read (d := d) (hn.put nd (.num 0)) hw
    refine ⟨v,?_⟩
    simp only [g,hx,hy,hd,hs,Option.bind_eq_bind,Option.bind_some,Option.pure_def,
      Option.some.injEq,exists_eq_left']
    exact ⟨⟨okWrite rfl rfl,okRead hv rfl rfl,trivial⟩,(hn.put nd (.num 0)).put nm _⟩)
  have hg := (Option.guard_eq_some' ()).mpr hl
  refine ⟨(0,ws'),?_⟩
  simp only [g,Option.bind_eq_bind,Option.pure_def] at hu'
  simp only [Instr.step,ha,hm',hcm,hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨issues hs,rfl,rfl,?_⟩
  intro n hn
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
  obtain ⟨_,_,he⟩ := List.mem_map.mp hn
  cases he
  rfl

set_option maxHeartbeats 1300000 in
theorem bulk (geo : Layout.Facts ℓ d) (hm : M.Ok) {dw sw dst src sz mb cm g vs}
    (h : Instr.step (ℓ.env d c t) s (.cpBulk dw sw dst src sz mb cm g) vs = some (r,z)) :
    ∃ choice, Accepted d M s (Instr.step (ℓ.env d c t) s (.cpBulk dw sw dst src sz mb cm g) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨addr,hd,_,hs,m,hmb,_,h1,_,h2,_,hc,ls,hls,_,hcm,_,hlen,_,hu,_⟩ := h
  have srcs : ∀ l ∈ ls, Layout.Data sw l := by
    intro l hl
    obtain ⟨_,_,he⟩ := mapM_mem hls _ hl
    exact Layout.locate he
  obtain ⟨vs',us',hl,hu',hscan⟩ := destinations (d := d) hm hlen hu (choose := by
    rintro ⟨w,ad⟩ hx ⟨_,_⟩ bs hb N hn
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨ld,hld,lf,hlf,_,hg,rfl⟩ := hb
    obtain ⟨nd,_,_⟩ := geo.bulk hc hx subcopy.1 hld
    obtain ⟨nf,_,_⟩ := geo.bulk hc hx subcopy.2 hlf
    obtain ⟨v,hv⟩ := read (d := d) hn srcs
    cases m with
    | none =>
      refine ⟨(v,.num 0),?_⟩
      simp only [hld,hlf,Option.mapM_none,Option.pure_def,Option.bind_some,Option.some.injEq,
        exists_eq_left',Option.toList_none,List.append_nil]
      split
      · exact ⟨⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩,hn.put nd v⟩
      · exact ⟨⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩,
          (hn.put nd v).put nf (.num 0)⟩
    | some m =>
      simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff,
        Option.bind_eq_some_iff] at hg
      obtain ⟨_,⟨_,ha,hg⟩,rfl⟩ := hg
      simp only [hld,hlf,Option.bind_some,Option.mapM_some,ha,Option.map_eq_map]
      cases g <;> simp only [Bool.false_eq_true,ite_true,ite_false,Option.bind_some] at hg ⊢
      all_goals
        simp only [Option.bind_eq_some_iff,Option.some.injEq] at hg
        try
          obtain ⟨_,hp,_,hq,_,hr,hg⟩ := hg
          simp only [hp,hq,hr,Option.bind_some]
        obtain ⟨_,hlm,rfl⟩ := hg
        obtain ⟨nm,_,hw⟩ := geo.bytes hlm
        by_cases h : lf.isEmpty
        · obtain ⟨u,hu⟩ := read (d := d) (hn.put nd v) hw
          refine ⟨(v,u),?_⟩
          simp only [hlm,Option.bind_some,Option.map_some,Option.some.injEq,exists_eq_left',h,
            ite_true,Option.toList_some,List.append_nil]
          exact ⟨⟨okRead hv rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩,
            (hn.put nd v).put nm _⟩
        · obtain ⟨u,hu⟩ := read (d := d) ((hn.put nd v).put nf (.num 0)) hw
          refine ⟨(v,u),?_⟩
          simp only [hlm,Option.bind_some,Option.map_some,Option.some.injEq,exists_eq_left',h,Option.toList_some]
          exact ⟨⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,okRead hu rfl rfl,trivial⟩,
            ((hn.put nd v).put nf (.num 0)).put nm _⟩)
  have g1 := (Option.guard_eq_some' ()).mpr h1
  have g2 := (Option.guard_eq_some' ()).mpr h2
  have gl := (Option.guard_eq_some' ()).mpr hl
  refine ⟨vs',?_⟩
  simp only [Option.bind_some] at hu'
  cases sz
  all_goals
    try simp only [eq_self] at g2
    simp only [Instr.step,hd,hs,hmb,g1,g2,hc,hls,hcm,gl,hu',Option.bind_eq_bind,
      Option.bind_some,Option.pure_def,Accepted]
    refine ⟨issues hscan,rfl,rfl,?_⟩
    intro n hn
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at hn
    obtain ⟨_,_,he⟩ := List.mem_map.mp hn
    split at he <;> cases he

/-! ## Bulk reductions

Changing the source bits preserves the arity check on each atomic
operation. Re-read each destination element at its own update. -/

private theorem elements {A : Type} {xs : List A} {i : Nat} {ys}
    {f g : A × Nat → Option (Access Loc Nat .unit)}
    (hm : M.Ok) (hy : (xs.zipIdx i).mapM f = some ys)
    (build : ∀ j x b, f (x,j) = some b → ∀ N : Mem, N.Ok →
      ∃ x' b' N', g (x',j) = some b' ∧ Real.tier b' = 1 ∧ Mem.Ok N' ∧
        ∀ src, (effect src b').Ok d N ∧ (effect src b').advance N = N') :
    ∃ (xs' : List A) (ys' : List (Access Loc Nat .unit)), xs'.length = xs.length ∧ (xs'.zipIdx i).mapM g = some ys' ∧
      (∀ b ∈ ys', Real.tier b = 1) ∧ ∀ src, Scan d M (ys'.map (effect src)) := by
  induction xs generalizing M i ys with
  | nil => exact ⟨[],[],rfl,rfl,by simp,fun _ => trivial⟩
  | cons x xs ih =>
    simp only [List.zipIdx_cons,List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at hy
    obtain ⟨b,hb,ys,hy,_⟩ := hy
    obtain ⟨x',b',N',hb',ht,hn,hok⟩ := build i x b hb M hm
    obtain ⟨xs',ys',hl,hy',ht',hs⟩ := ih hn hy
    refine ⟨x'::xs',b'::ys',by simp [hl],?_,?_,?_⟩
    · simp [List.zipIdx_cons,List.mapM_cons,hb',hy']
    · simpa [ht] using ht'
    · intro src
      rw [List.map_cons,Scan,(hok src).2]
      exact ⟨(hok src).1,hs src⟩

private theorem arity {op : AtomOp} {x : Nat} {a : AtomUpd}
    (h : AtomUpd.of op [x] = some a) (y : Nat) : ∃ a', AtomUpd.of op [y] = some a' := by
  cases op <;> first | exact ⟨_,rfl⟩ | cases h

set_option maxHeartbeats 700000 in
theorem reduce (geo : Layout.Facts ℓ d) (hm : M.Ok) {s z : TState Reg} {r : StepOut Loc}
    {dst src k o n v us}
    (h : Instr.step (ℓ.env d c t) s (.cpReduce dst src k o n) (v,us) = some (r,z)) :
    ∃ choice, Accepted d M s (Instr.step (ℓ.env d c t) s (.cpReduce dst src k o n) choice) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨sz,ha,_,⟨hal,hn,hlen⟩,_,hd,ld,hld,_,hs,ls,hls,_,hes,_⟩ := h
  obtain ⟨nd,_,hw⟩ := geo.bytes hld
  obtain ⟨v',hv⟩ := read (d := d) hm (geo.bytes hls).2.2
  let mk := fun (v : Val) (u,j) => do
    let a ← AtomUpd.of o [(v.part (8 * n) j).getD 0]
    pure (⟨(ld.drop (n * j)).take n,
      .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom a n) none u⟩ : Access Loc Nat .unit)
  obtain ⟨us',es',hu',he',tier,hscan⟩ := elements (d := d) (g := mk v') (f := mk v) hm hes (by
    rintro j u b hb N hN
    obtain ⟨u',hr⟩ := read (d := d) (ls := (ld.drop (n*j)).take n) hN
      (fun _ hx => hw _ (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
    have existsUpdate : ∃ a, mk v' (u',j) = some ⟨(ld.drop (n*j)).take n,
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom a n) none u'⟩ := by
      simp only [mk,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb
      obtain ⟨_,h,_⟩ := hb
      obtain ⟨a',h'⟩ := arity h ((v'.part (8 * n) j).getD 0)
      exact ⟨a',by simp [mk,h']⟩
    obtain ⟨a,ha⟩ := existsUpdate
    exact ⟨u',_,N.put ((ld.drop (n*j)).take n) (((Upd.atom a n).eval u').getD u'),
      ha,rfl,hN.put nd.drop.take _,fun _ => ⟨okRead hr rfl rfl,rfl⟩⟩)
  have hg := (Option.guard_eq_some' (p := sz % 2 ^ 32 % 16 = 0 ∧ 0 < n ∧
    us'.length = sz % 2 ^ 32 / n) ()).mpr ⟨hal,hn,hu'.trans hlen⟩
  refine ⟨(v',us'),?_⟩
  simp only [mk,Option.bind_eq_bind,Option.pure_def,Option.bind_some] at he'
  simp only [Instr.step,ha,hg,hd,hld,hs,hls,Option.bind_eq_bind,Option.bind_some,
    Option.pure_def]
  erw [he']
  refine ⟨?_,rfl,rfl,by simp⟩
  let first : Access Loc Nat .unit := ⟨ls,.read .weak (.feed .src) v'⟩
  change Scan d M (unitSteps ([first] ++ es') ++ [] ++ [])
  rw [List.append_nil,List.append_nil,grouped (by simp [first,Real.tier]) tier (.inl rfl)]
  exact ⟨okRead hv rfl rfl, hscan _⟩

/-! ## Replay of an independent step

Retain choices for the parts of the step independent of memory and use
the actual values for the rest. One-shot queries may fail. A group
completion marker itself makes no read. -/

variable {g : Guard Reg} {i : Instr Reg}

private theorem async (geo : Layout.Facts ℓ d) (hm : M.Ok) {dst src k n v}
    (h : Instr.step (ℓ.env d c t) s (.cpAsync dst src k n) v = some (r,z)) :
    ∃ v', Accepted d M s (Instr.step (ℓ.env d c t) s (.cpAsync dst src k n) v') := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Option.pure_def] at h
  obtain ⟨_,hn,_,hbound,_,hd,_,hld,_,hs,hrd⟩ := h
  have hg := (Option.guard_eq_some' ()).mpr hbound
  split at hrd
  · rename_i hz
    refine ⟨v,?_⟩
    simp only [Instr.step,hn,hd,hld,hs,hz,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_true,List.nil_append]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okWrite rfl rfl,trivial⟩
    · trivial
  · rename_i hnz
    simp only [Option.bind_eq_some_iff] at hrd
    obtain ⟨_,he,_⟩ := hrd
    obtain ⟨v',hv⟩ := read (d := d) hm (geo.bytes he).2.2
    refine ⟨v',?_⟩
    simp only [Instr.step,hn,hg,hd,hld,hs,hnz,he,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,Accepted,ite_false]
    refine ⟨?_,rfl,rfl,by simp⟩
    split
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,okWrite rfl rfl,trivial⟩
    · exact ⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩

/-- `tcgen05.cp` on one CTA, stated for any environment whose shared bytes are data and whose spans hold distinct
cells (as `Layout.Facts` gives a launch's), so the kernel never evaluates `cpWords` against a launch's locations. -/
private theorem tcCp_accepted {env : Env Reg Loc} (hside : env.sides = some [.own])
    (bytes : ∀ {n ls}, env.bytes (.sp .shared) 4 4 n = some ls → ∀ l ∈ ls, Layout.Data (.sp .shared) l)
    (span : ∀ {a cs}, env.span a 128 8 = some cs → cs.Nodup)
    (hm : M.Ok) {s z : TState Reg} {dd sd : Src Reg} {o : Nat} {vs : List Val} {r : StepOut Loc}
    (h : Instr.step env s (.tcCp dd o sd) vs = some (r,z)) :
    ∃ q, Accepted d M s (Instr.step env s (.tcCp dd o sd) q) := by
  simp only [Instr.step,hside,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
    Option.guard_eq_some',Option.pure_def] at h
  obtain ⟨_,ha,_,hd,_,hc,_,hlen,_,hu,_⟩ := h
  obtain ⟨vs,us,hl,hu',hs⟩ := destinations (d := d) hm hlen hu (choose := by
    rintro side hx _ bs hb N hn
    obtain rfl := List.mem_singleton.mp hx
    simp only [Option.bind_some,mapM_some_self,Option.bind_eq_some_iff,Option.some.injEq] at hb
    obtain ⟨ls,hs,_,he,rfl⟩ := hb
    have data : ∀ l ∈ ls, Layout.Data (.sp .shared) l := by
      obtain ⟨_,hls,rfl⟩ := Option.map_eq_some_iff.mp hs
      intro l hl
      obtain ⟨_,hx,hy⟩ := List.mem_flatten.mp hl
      obtain ⟨⟨_,_⟩,_,h⟩ := mapM_mem hls _ hx
      exact bytes h _ hy
    obtain ⟨v,hv⟩ := read (d := d) hn data
    refine ⟨v,?_⟩
    simp only [Option.bind_some,mapM_some_self,hs,he,Option.some.injEq,exists_eq_left']
    exact ⟨⟨okRead hv rfl rfl,okWrite rfl rfl,trivial⟩,hn.put (span he) v⟩)
  have hg := (Option.guard_eq_some' ()).mpr hl
  refine ⟨vs,?_⟩
  simp only [Instr.step,ha,hd,hc,hside,hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  exact ⟨issues hs,rfl,rfl,by simp⟩

private def stored (p : List Loc × Nat) : Access Loc Nat .unit :=
  ⟨p.1,.write .weak (p.2 % 2^32)⟩

/-- Choose the barrier read in the memory *after* the entire vector
of stores, even if the signal's footprint overlaps a destination. -/
private theorem storeScan (hm : M.Ok) (xs : List (List Loc × Nat)) (n : Nat)
    {ls : List Loc} {w : Win} (hw : ∀ l ∈ ls, Layout.Data w l)
    (nd : ∀ p ∈ xs, p.1.Nodup) :
    ∃ v, ∀ src : Nat → Val, Scan d M
      ((xs.map stored ++ [Access.signal ls (.mb 0 (-(4 * n : Nat) : Int)) v]).map (effect src)) := by
  induction xs generalizing M with
  | nil =>
    obtain ⟨v,hv⟩ := read (d:=d) hm hw
    exact ⟨v,fun _ => ⟨okRead hv rfl rfl,trivial⟩⟩
  | cons p xs ih =>
    obtain ⟨v,tail⟩ := ih (hm.put (nd p (by simp)) (.num (p.2 % 2^32)))
      (fun q hq => nd q (List.mem_cons_of_mem _ hq))
    exact ⟨v,fun src => ⟨okWrite rfl rfl,tail src⟩⟩

private theorem storeOrder (xs : List (List Loc × Nat)) (ls : List Loc) (n : Nat) (v : Val) :
    let bs := xs.map stored ++ [Access.signal ls (.mb 0 (-(4 * n : Nat) : Int)) v]
    byTier id bs = bs := by
  have tiers (k : Nat) : (xs.map stored).filter (fun b => Real.tier (id b) == k) =
      if 2 = k then xs.map stored else [] := by
    split
    · rename_i e
      subst k
      exact List.filter_eq_self.mpr (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; rfl)
    · rename_i ne
      apply List.filter_eq_nil_iff.mpr
      intro b hb h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
      exact ne (beq_iff_eq.mp h)
  simp only [byTier,List.range_succ,List.range_zero,List.flatMap_append,List.flatMap_nil,
    List.flatMap_cons,List.filter_append,tiers]
  simp [Real.tier,Access.signal,Upd.obj]

private theorem storeAsync (geo : Layout.Facts ℓ d) (hm : M.Ok) {dst xs mb v}
    (h : Instr.step (ℓ.env d c t) s (.stAsync dst xs mb) v = some (r,z)) :
    ∃ q, Accepted d M s (Instr.step (ℓ.env d c t) s (.stAsync dst xs mb) q) := by
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,g,_,hd,_,hb,_,hr,_,g',ls,he,lm,hb',vs,hv,_⟩ := h
  obtain ⟨q,hq⟩ := storeScan (d:=d) hm (ls.zip vs) xs.length (geo.bytes hb').2.2
    (fun p hp => ((geo.elems he).2 _ (List.of_mem_zip hp).1).1)
  refine ⟨q,?_⟩
  simp only [Instr.step,g,hd,hb,hr,g',he,hb',hv,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
  refine ⟨?_,rfl,rfl,by simp⟩
  let bs := (ls.zip vs).map stored ++ [Access.signal lm (.mb 0 (-(4 * xs.length : Nat) : Int)) q]
  apply issues (us:=[bs]) (i:=.storeMb)
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,unitSteps]
  rw [show byTier id bs = bs from storeOrder _ _ _ _]
  exact hq _

set_option maxHeartbeats 1800000 in
theorem active (geo : Layout.Facts ℓ d) (hm : M.Ok) {choice : Choice i}
    (hi : independent i) (h : Instr.step (ℓ.env d c t) s i choice = some (r,z)) :
    ∃ q, Accepted d M s (Instr.step (ℓ.env d c t) s i q) := by
  cases i <;> try cases hi
  case stAsync => exact storeAsync geo hm h
  case cpBulk => exact bulk geo hm h
  case cpAsync => exact async geo hm h
  case cpReduce =>
    obtain ⟨v,us⟩ := choice
    exact reduce geo hm h
  case tryCancel =>
    obtain ⟨answer,ws⟩ := choice
    exact cancel geo hm h
  case ld | ldNc =>
    simp only [Instr.step] at h ⊢
    exact load geo hm h (fun _ _ hv => ⟨_,rfl,okRead hv rfl rfl,rfl⟩)
  case atom sem sp k o dst a srcs =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hs,_,hu,_⟩ := h
    obtain ⟨v,hv⟩ := read (d := d) hm (geo.bytes he).2.2
    obtain ⟨n,hn⟩ := Loaded.exists k v
    have hg := (Option.guard_eq_some' ()).mpr hn
    refine ⟨(v,n),?_⟩
    simp only [Instr.step,ha,he,hs,hu,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case red sem sp k m o a srcs =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,ls,he,_,hs,xs,hu,_⟩ := h
    obtain ⟨hl,hdata⟩ := geo.elems he
    obtain ⟨us,hus,hscan⟩ := reduction (d := d) hm k sem (xs := ls.zip xs) (w := sp) (fun p hp => by
      obtain ⟨nd,_,hw⟩ := hdata _ (List.of_mem_zip hp).1
      exact ⟨nd,hw⟩)
    have hg := (Option.guard_eq_some' (p := us.length = m) ()).mpr (by
      rw [hus,List.length_zip,hl,(mapM_getElem? hu).1,List.length_range,Nat.min_self])
    refine ⟨us,?_⟩
    simp only [Instr.step,ha,he,hs,hu,hg,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨hscan,rfl,rfl,by simp⟩
  case commit =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
      Option.pure_def] at h
    obtain ⟨_,ha,_,hcm,_,hlen,_,hu,_⟩ := h
    obtain ⟨ws,us,hl,hu',hs⟩ := destinations (d := d) hm hlen hu (choose := by
      rintro ⟨w,ad⟩ _ _ bs hb N hn
      simp only [Option.bind_eq_some_iff,Option.some.injEq] at hb
      obtain ⟨_,hx,_,he,rfl⟩ := hb
      obtain ⟨nd,_,hw⟩ := geo.bytes he
      obtain ⟨v,hv⟩ := read (d := d) hn hw
      refine ⟨v,?_⟩
      simp only [hx,he,Option.bind_some,Option.some.injEq,exists_eq_left']
      exact ⟨⟨okRead hv rfl rfl,trivial⟩,hn.put nd _⟩)
    have hg := (Option.guard_eq_some' ()).mpr hl
    refine ⟨ws,?_⟩
    simp only [Instr.step,ha,hcm,hg,hu',Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨issues hs,rfl,rfl,by simp⟩
  case mbInval =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_⟩ := h
    obtain ⟨v,hv⟩ := read (d := d) hm (geo.bytes he).2.2
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case arrive =>
    obtain ⟨_,n⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hk,_,hc,_,ht,_⟩ := h
    obtain ⟨v,hv⟩ := read (d := d) hm (geo.bytes he).2.2
    refine ⟨(v,n),?_⟩
    simp only [Instr.step,ha,he,hk,hc,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case mbTx =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,ht,_⟩ := h
    obtain ⟨v,hv⟩ := read (d := d) hm (geo.bytes he).2.2
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,ht,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case test =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_,hh,_,hp,_⟩ := h
    obtain ⟨v,hv⟩ := read (d := d) hm (geo.bytes he).2.2
    refine ⟨v,?_⟩
    simp only [Instr.step,ha,he,hh,hp,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted]
    exact ⟨⟨okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case cpArrive inc mb =>
    obtain ⟨_,_⟩ := choice
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,ha,_,he,_⟩ := h
    obtain ⟨nd,_,hw⟩ := geo.bytes he
    obtain ⟨w,hs⟩ := read (d := d) hm hw
    obtain ⟨v,hv⟩ := read (d := d) (hm.put nd (((Upd.mb 0 (-1)).eval w).getD w)) hw
    refine ⟨(v,w),?_⟩
    cases inc <;>
      simp only [Instr.step,ha,he,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Accepted,
        Bool.false_eq_true,ite_false,ite_true]
    · exact ⟨⟨okRead hs rfl rfl,trivial⟩,rfl,rfl,by simp⟩
    · exact ⟨⟨okRead hs rfl rfl,okRead hv rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case mma k dst o a aT b i ms en =>
    cases hx : (ℓ.env d c t).mmaOf s k dst o a aT b i ms en with
    | none => simp [Instr.step,hx] at h
    | some x =>
      obtain ⟨ho,_,_,_,_,hf,_,hr,_,hd,_⟩ := mmaStep_cases (ℓ.pair_none d geo.paired c t) hx h
      exact product geo.paired hm hx ho hf hr hd
  case tcCp =>
    exact tcCp_accepted (ℓ.sides d geo.paired c t) (fun h => (geo.bytes h).2.2) (fun h => (geo.span h le_rfl (by decide)).1) hm h
  all_goals
    refine ⟨choice,?_⟩
    rw [h]
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
  case trap => cases h
  case clcQuery =>
    obtain ⟨_,_,h⟩ := h
    split at h <;> simp [Option.bind_eq_some_iff] at h <;> cases_type* And Exists <;>
      subst_vars <;> exact ⟨trivial,rfl,rfl,by simp⟩
  case st =>
    obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := h
    exact ⟨stores _ _ _,rfl,rfl,by simp⟩
  case mbInit =>
    obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl⟩ := h
    exact ⟨⟨okWrite rfl rfl,trivial⟩,rfl,rfl,by simp⟩
  case unpack w ds a =>
    obtain ⟨v,_,rfl,rfl⟩ := h
    have hc := registerClocks Prod.fst (fun p => v / 2 ^ (p.2 * w) % 2 ^ w) ds.zipIdx s
    exact ⟨trivial,hc.1,hc.2,by simp⟩
  all_goals
    cases_type* And Exists
    subst_vars
    exact ⟨trivial,rfl,rfl,by simp⟩

/-- Keep the actual successor of an accepted instruction. This also
lets a caller retain facts about a silent choice on that transition. -/
theorem accepted (geo : Layout.Facts ℓ d)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,i))
    (hf : s.fault = false) (hg : g.eval (ℓ.env d c t) s = some true)
    (hi : independent i) {q : Choice i}
    (hq : Accepted d M s (Instr.step (ℓ.env d c t) s i q)) :
    ∃ r' z', Instr.step (ℓ.env d c t) s i q = some (r',z') ∧
      Valid (ℓ.env d c t) s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧ Writes Action r' ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = 0 := by
  cases he : Instr.step (ℓ.env d c t) s i q with
  | none => rw [he] at hq; cases hq
  | some p =>
    obtain ⟨r',z'⟩ := p
    rw [he] at hq
    obtain ⟨hs,hc,hz,hcancel⟩ := hq
    refine ⟨r',z',rfl,?_,hs,hc,hz,writes geo hi he,hcancel⟩
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,hg,he]⟩

theorem replay (geo : Layout.Facts ℓ d) (hm : M.Ok)
    (line : (ℓ.env d c t).code[s.pc]? = some (g,i))
    (off : g.eval (ℓ.env d c t) s = some false ∨ independent i)
    (h : Valid (ℓ.env d c t) s r z) :
    ∃ r' z', Valid (ℓ.env d c t) s r' z' ∧ Serial d M r' ∧
      z'.meets = s.meets ∧ z'.clu = s.clu ∧ Writes Action r' ∧
      ∀ n, Ev.issue (.tryCancel n) ∈ r'.own.flatten → n = 0 := by
  unfold Valid at h
  rw [line] at h
  obtain ⟨q,h⟩ := h
  simp only [step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some'] at h
  obtain ⟨_,hf,b,hg,h⟩ := h
  cases b with
  | false =>
    refine ⟨⟨[],[]⟩,s.adv,?_,trivial,rfl,rfl,silent,by simp⟩
    unfold Valid
    rw [line]
    exact ⟨q,by simp [step,hf,hg]⟩
  | true =>
    have hi := off.resolve_left (by simp [hg])
    obtain ⟨q',hq⟩ := active geo hm hi (choice := q) h
    obtain ⟨r',z',_,h'⟩ := accepted geo line hf hg hi hq
    exact ⟨r',z',h'⟩

end Lachesis.Realizable.Single
