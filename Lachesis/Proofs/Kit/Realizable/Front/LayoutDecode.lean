import Front.Prog

/-!
# Recover the code and declarations of a successful decode

The loop and layout arguments both start here. Neither needs to
unfold the other pass to extract its own input and successful result.
-/

namespace Lachesis.Realizable.Layout

open Front

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {xs : List (α × β)} {k : α} {b : β}
    (h : xs.lookup k = some b) : (k,b) ∈ xs := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} :
    (x >>= f) = .ok r ↔ ∃ u, x = .ok u ∧ f u = .ok r := by
  cases x <;> simp [Bind.bind, Except.bind]

theorem pure_ok {α : Type} {x y : α} : (pure x : Except String α) = .ok y ↔ x = y :=
  ⟨fun h => Except.ok.inj h,fun h => by rw [h]; rfl⟩

theorem skip_if {α : Type} {p : Prop} [Decidable p] {x y : Except String α} {r : α}
    (h : (if p then x else y) = .ok r) (hx : x ≠ .ok r) : y = .ok r := by
  split at h
  · exact (hx h).elim
  · exact h

private theorem preserve {xs : List BItem} {acc out : Array BItem}
    {f : BItem → Array BItem → Except String (ForInStep (Array BItem))}
    (step : ∀ item a v, f item a = .ok v →
      ∃ b, v = .yield b ∧ bodyVars b.toList = bodyVars a.toList ++ bodyVars [item])
    (run : forIn xs acc f = .ok out) :
    bodyVars out.toList = bodyVars acc.toList ++ bodyVars xs := by
  induction xs generalizing acc with
  | nil =>
    rw [List.forIn_nil] at run
    obtain rfl := pure_ok.mp run
    simp [bodyVars]
  | cons i is ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,h,tail⟩ := bind_ok.mp run
    obtain ⟨b,rfl,eq⟩ := step i acc v h
    rw [ih (acc := b) tail,eq,List.append_assoc]
    simp [bodyVars,List.filterMap_cons]
    split <;> simp

set_option maxHeartbeats 2000000 in
/-- Lowering a policy may insert statements but cannot add, reorder or
remove any storage declarations. -/
theorem lower_vars {xs ys : List BItem} (h : lowerPolicies xs = .ok ys) :
    bodyVars ys = bodyVars xs := by
  unfold lowerPolicies at h
  dsimp only at h
  split at h
  · obtain rfl := pure_ok.mp h
    rfl
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨out,loop,h⟩ := bind_ok.mp h
  obtain rfl := pure_ok.mp h
  suffices hh : bodyVars out.toList = bodyVars (#[] : Array BItem).toList ++ bodyVars xs by
    simpa [bodyVars] using hh
  refine preserve ?_ loop
  intro item a v hx
  cases item <;> dsimp only at hx
  all_goals repeat' first | contradiction | split at hx
  all_goals
    obtain rfl := pure_ok.mp hx
    refine ⟨_,rfl,?_⟩
    simp [bodyVars]

def Source (text : String) (V : Vars) : Prop :=
  ∃ ver ts rest tops name ps dirs body ds texts decls named users j layout,
    lex text = some (.word ".version" :: .word ver :: .word ".target" :: ts) ∧
    targetsOf ts = .ok rest ∧ topsOf rest = .ok tops ∧ Top.entry name ps dirs body ∈ tops ∧
    (∀ d ∈ ds, Top.decl d ∈ tops) ∧
    varsOf (ds ++ ps ++ bodyVars body) = .ok (texts,decls) ∧
    (∃ ys, lowerPolicies body = .ok ys ∧ namedOf texts decls users ys = .ok named) ∧
    PTX.buildLayout (decls.drop j ++ decls.take j) named = .ok layout ∧
    Vars.of (apart texts) layout = .ok V

set_option maxHeartbeats 500000 in
/-- Recover the layout input and lift any instruction invariant from
`codeOf` to the decoded body. -/
theorem decoded {text : String} {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Source text d.V ∧ ∀ P : Instr Reg → Prop,
      (∀ {E F n vs body s s' b l n' k v' fr code ys},
        (readBody E d.V F n vs body).run s = .ok ((b,l,n',k,v',fr),s') →
        codeOf [b] = .ok (code,ys) → ∀ p ∈ code, P p.2) →
      ∀ p ∈ d.body, P p.2 := by
  unfold decodeKernelText decodeKernelTextAt at hd
  split at hd
  swap
  · cases hd
  rename_i ts hts
  split at hd
  swap
  · cases hd
  obtain ⟨rest,htargets,hd⟩ := bind_ok.mp hd
  obtain ⟨tops,htops,hd⟩ := bind_ok.mp hd
  have hd := skip_if hd (fun e => by cases e)
  generalize he : (tops.filterMap fun
      | .entry nm ps dirs body => if (none : Option String).all (· == nm) then some (nm,ps,dirs,body) else none
      | _ => none) = es at hd
  rcases es with _ | ⟨⟨nm,ps,dirs,body⟩,_|⟨_,_⟩⟩
  · cases hd
  swap
  · cases hd
  obtain ⟨_,heq,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp heq
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  have hd := skip_if hd (fun e => by cases e)
  extract_lets _ at hd
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  repeat have hd := skip_if hd (fun e => by cases e)
  obtain ⟨_,_,hd⟩ := bind_ok.mp hd
  obtain ⟨adjusted,lowered,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨texts,decls⟩,hvars,hd⟩ := bind_ok.mp hd
  rw [lower_vars lowered] at hvars
  obtain ⟨named,hnamed,hd⟩ := bind_ok.mp hd
  obtain ⟨layout,hlayout,hd⟩ := bind_ok.mp hd
  obtain ⟨V,hV,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨⟨b,l,n,k,v,f⟩,s⟩,hb,hd⟩ := bind_ok.mp hd
  obtain ⟨⟨code,ys⟩,hc,hd⟩ := bind_ok.mp hd
  obtain rfl := pure_ok.mp hd
  constructor
  · have hin := List.mem_filterMap.mp ((congrArg (fun xs => (nm,ps,dirs,body) ∈ xs) he).mpr (List.mem_singleton_self _))
    obtain ⟨top,hm,h⟩ := hin
    cases top <;> simp only [reduceCtorEq,Option.some.injEq,Prod.mk.injEq,Option.all_none,ite_true] at h
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    refine ⟨_,_,rest,tops,_,_,_,_,_,texts,decls,named,_,_,layout,hts,htargets,htops,hm,?_,hvars,⟨_,lowered,hnamed⟩,hlayout,hV⟩
    intro d h
    obtain ⟨top, member, reads⟩ := List.mem_filterMap.mp (List.mem_of_mem_filter h)
    cases top <;> simp only [reduceCtorEq, Option.some.injEq] at reads
    cases reads
    exact member
  · exact fun P ok => ok hb hc

end Lachesis.Realizable.Layout
