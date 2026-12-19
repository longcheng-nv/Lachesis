import Proofs.Kit.CopySites

/-! Source-side inversion for ordinary full-width asynchronous copies
and linear bulk transfers. A unit access which is not a write uses only
bytes in the global source window. No execution graph is required. -/
namespace Lachesis.CopyFeeds
open Lachesis.Front
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {L : Type} {e : Env Nat L} {s u : TState Nat} {r : StepOut L}
    {g : Guard Nat} {dst src size mb : Src Nat} {us : List (Access L Nat .unit)}
    {b : Access L Nat .unit} {l : L}

theorem sample (line : e.code[s.pc]? = some (g,.cpAsync dst src 16 (.imm 16)))
    (v : Valid e s r u) (issued : us ∈ r.unit) (mem : b ∈ us)
    (rd : b.op.writes = false) (hit : l ∈ b.fp) :
    ∃ a, e.locate (.sp .global) 1 a = some l := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,_,h⟩|⟨_,rfl,_⟩
  case inr => simp at issued
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨m,hm,_,_,_,_,_,_,_,_,h⟩ := h
  change some 16 = some m at hm
  cases hm
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨_,source,rfl,_⟩ := h
  simp at issued
  subst us
  simp at mem
  rcases mem with rfl|rfl
  · obtain ⟨j,lt,atJ⟩ := CopySites.byte source hit
    exact ⟨_,atJ⟩
  contradiction

theorem bulk (line : e.code[s.pc]? = some (g,.cpBulk .cluster (.sp .global)
      dst src (.bytes size) (some mb) none false))
    (v : Valid e s r u) (issued : us ∈ r.unit) (mem : b ∈ us)
    (rd : b.op.writes = false) (hit : l ∈ b.fp) :
    ∃ a, e.locate (.sp .global) 1 a = some l := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,_,h⟩|⟨_,rfl,_⟩
  case inr => simp at issued
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨_,_,_,_,_,hm,_,_,_,_,_,_,h⟩ := h
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨ls,srcBytes,mask,hmask,_,_,units,hunits,rfl,_⟩ := h
  have mask0 : mask = none := (Option.some.inj hmask).symm
  subst mask
  obtain ⟨⟨⟨dw,ad⟩,v,w⟩,hz,he⟩ := mapM_mem hunits us issued
  have pair := (List.of_mem_zip hz).1
  simp [Env.dests] at pair
  obtain ⟨rfl,rfl⟩ := pair
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨ld,_,lf,_,sg,hsg,rfl⟩ := he
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rfl|rfl)|ms)|fill
  · obtain ⟨p,_,loc⟩ := mapM_mem srcBytes l hit
    exact ⟨p,loc⟩
  · contradiction
  · simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hm
    obtain ⟨addr,_,rfl⟩ := hm
    simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hsg
    obtain ⟨b',hb,rfl⟩ := hsg
    simp at ms
    subst b
    simp [Option.bind_eq_some_iff] at hb
    obtain ⟨_,_,rfl⟩ := hb
    contradiction
  · split at fill
    · simp at fill
    simp at fill
    subst b
    contradiction

#print axioms sample
#print axioms bulk
end Lachesis.CopyFeeds
