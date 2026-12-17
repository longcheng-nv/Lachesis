import Proofs.Kit.Kit
import Proofs.Kit.Step

/-! Invert thread-issued copies at the byte touched by a unit write.
The destination and the completion object have separate witnesses. -/
namespace Lachesis.CopySites
open Lachesis.Front
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {L : Type} {e : Env Nat L} {s u : TState Nat} {r : StepOut L}
    {g : Guard Nat} {dst src size mb : Src Nat} {us : List (Access L Nat .unit)}
    {b : Access L Nat .unit} {l : L}

theorem byte {w : Win} {al n k : Nat} {fp : List L}
    (loc : e.bytes w al k n = some fp) (hit : l ∈ fp) :
    ∃ j < k, e.locate w 1 (n+j) = some l := by
  simp only [Env.bytes,Option.bind_eq_bind,Option.bind_eq_some_iff] at loc
  obtain ⟨_,_,p⟩ := loc
  obtain ⟨j,hj,atByte⟩ := mapM_mem p _ hit
  exact ⟨_,List.mem_range.mp hj,atByte⟩

theorem sample (line : e.code[s.pc]? = some (g,.cpAsync dst src 16 (.imm 16)))
    (v : Valid e s r u) (issued : us ∈ r.unit) (mem : b ∈ us)
    (wr : b.op.writes = true) (hit : l ∈ b.fp) :
    ∃ a, s.val e dst = some a ∧ b.op = .copy 0 ∧
      ∃ j < 16, e.locate (.sp .shared) 1 (a+j) = some l := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,_,h⟩|⟨_,rfl,_⟩
  case inr => simp at issued
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨m,hm,_,_,a,ha,fp,addr,_,_,h⟩ := h
  change some 16 = some m at hm
  cases hm
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨_,_,rfl,_⟩ := h
  simp at issued
  subst us
  simp at mem
  rcases mem with rfl|rfl
  · contradiction
  exact ⟨_,ha,rfl,byte addr (List.mem_of_mem_take hit)⟩

def Signal (op : Op Nat .unit) :=
  ∃ n v, op = .rmw (.strong (.relaxed,.release) .cluster) (.mb 0 (-(n : Int))) none v

/-- Linear, non-multicast bulk copies from global into cluster shared
memory, with a mandatory completion object and no multicast routing. -/
theorem bulkExact (line : e.code[s.pc]? = some (g,.cpBulk .cluster (.sp .global)
      dst src (.bytes size) (some mb) none false))
    (v : Valid e s r u) (issued : us ∈ r.unit) (mem : b ∈ us)
    (wr : b.op.writes = true) (hit : l ∈ b.fp) :
    (∃ a n j, s.val e dst = some a ∧ s.val e size = some n ∧ j < n%2^32 ∧
      b.op = .copy 0 ∧ e.locate .cluster 1 (a+j) = some l) ∨
    (∃ a n v, s.val e mb = some a ∧ s.val e size = some n ∧
      e.mbar .cluster a = some b.fp ∧
      b.op = .rmw (.strong (.relaxed,.release) .cluster) (.mb 0 (-((n%2^32 : Nat) : Int))) none v ∧
      ∃ j < 8, e.locate .cluster 1 (a+j) = some l) := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,_,h⟩|⟨_,rfl,_⟩
  case inr => simp at issued
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨a,ha,x,_,m,hm,_,_,_,_,ps,cp,h⟩ := h
  simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨ls,_,mask,hmask,_,_,units,hunits,rfl,_⟩ := h
  have mask0 : mask = none := (Option.some.inj hmask).symm
  subst mask
  obtain ⟨⟨⟨dw,ad⟩,v,w⟩,hz,he⟩ := mapM_mem hunits us issued
  have pair := (List.of_mem_zip hz).1
  simp [Env.dests] at pair
  obtain ⟨rfl,rfl⟩ := pair
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at he
  obtain ⟨ld,hld,lf,hlf,sg,hsg,rfl⟩ := he
  simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cp
  obtain ⟨n,hn,_,_,rfl⟩ := cp
  simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with ((rfl|rfl)|ms)|fill
  · contradiction
  · obtain ⟨⟨o,q⟩,mem,hq⟩ := mapM_mem hld l hit
    rw [List.partition_eq_filter_filter] at mem
    have inList := (List.mem_filter.mp mem).1
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp inList
    cases eq
    exact .inl ⟨_,_,_,ha,hn,List.mem_range.mp hj,rfl,hq⟩
  · simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hm
    obtain ⟨addr,addrEq,rfl⟩ := hm
    simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hsg
    obtain ⟨b',hb,rfl⟩ := hsg
    simp at ms
    subst b
    simp [Option.bind_eq_some_iff] at hb
    obtain ⟨fp,loc,rfl⟩ := hb
    refine .inr ⟨_,_,w,addrEq,hn,loc,?_,byte loc hit⟩
    simp [Access.signal]
  · split at fill
    · simp at fill
    simp at fill
    subst b
    obtain ⟨p,mem,_⟩ := mapM_mem hlf l hit
    simp [List.partition_eq_filter_filter] at mem
    obtain ⟨⟨_,_,rfl⟩,bad⟩ := mem
    cases bad

theorem bulk (line : e.code[s.pc]? = some (g,.cpBulk .cluster (.sp .global)
      dst src (.bytes size) (some mb) none false))
    (v : Valid e s r u) (issued : us ∈ r.unit) (mem : b ∈ us)
    (wr : b.op.writes = true) (hit : l ∈ b.fp) :
    (∃ a n j, s.val e dst = some a ∧ s.val e size = some n ∧ j < n%2^32 ∧
      b.op = .copy 0 ∧ e.locate .cluster 1 (a+j) = some l) ∨
    (∃ a, s.val e mb = some a ∧ Signal b.op ∧
      ∃ j < 8, e.locate .cluster 1 (a+j) = some l) := by
  rcases bulkExact line v issued mem wr hit with dst | ⟨a,n,w,addr,_,_,op,h⟩
  · exact .inl dst
  exact .inr ⟨a,addr,⟨_,w,op⟩,h⟩

end Lachesis.CopySites
