import Proofs.Kit.CopySites
import Proofs.Kit.BytePhase

namespace Lachesis.BulkRounds
open Lachesis.Front
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A non-multicast linear bulk copy has a single unit with exactly
one signal. Its debit is the size read from the instruction. -/
theorem issued {L : Type} {e : Env Nat L} {s u : TState Nat} {r : StepOut L}
    {dst src size mb : Src Nat}
    (line : e.code[s.pc]? = some (none,.cpBulk .cluster (.sp .global)
      dst src (.bytes size) (some mb) none false))
    (v : Valid e s r u) :
    ∃ a n fp ls ld v w, s.val e mb = some a ∧ s.val e size = some n ∧
      e.mbar .cluster a = some fp ∧
      r.unit = [[⟨ls,.read .weak (.feed .src) v⟩, ⟨ld,.copy 0⟩,
        ⟨fp,.rmw (.strong (.relaxed,.release) .cluster) (.mb 0 (-((n%2^32 : Nat) : Int))) none w⟩]] ∧
      r.own = [[.issue .bulkMb]] ∧ u.pc = s.pc+1 := by
  unfold Valid at v
  rw [line] at v
  rcases post_of_step v with ⟨_,vs,h⟩|⟨off,_⟩
  case inr => cases off
  change List (Val × Val) at vs
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨a,_,x,_,m,hm,_,_,_,_,ps,cp,ls,_,mask,hmask,_,good,units,hunits,rfl,rfl⟩ := h
  simp only [Option.mapM_some,Option.map_eq_map,Option.map_eq_some_iff] at hm
  obtain ⟨addr,addrEq,rfl⟩ := hm
  have mask0 : mask = none := (Option.some.inj hmask).symm
  subst mask
  simp [guard,Env.dests] at good
  obtain ⟨⟨val,w⟩,rfl⟩ := List.length_eq_one_iff.mp good
  simp only [Env.copies,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at cp
  obtain ⟨n,hn,_,_,rfl⟩ := cp
  simp [Env.dests,List.partition_eq_filter_filter,Option.bind_eq_some_iff,List.mapM_cons] at hunits
  obtain ⟨ld,lf,fp,⟨_,fl,loc⟩,rfl⟩ := hunits
  have empty : (List.filter (not ∘ fun x : Option Nat × Nat => x.1.isSome)
      (List.map (fun j => (some (x+j),a+j)) (List.range (n%4294967296)))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    simp
  rw [empty] at fl
  simp at fl
  subst lf
  exact ⟨addr,n,fp,ls,ld,val,w,addrEq,hn,loc,by simp [Access.signal],rfl,rfl⟩

/-- Each transaction has a positive, representable size. The Boolean
selects whether completion precedes the arrival in the local order. -/
structure Transfer where
  bytes : Nat
  pos : 0 < bytes
  fit : bytes < 2^20
  reversed : Bool

def start (p : Nat) : Val := .mbar ⟨1,p,1,0⟩

def applyPair (t : Transfer) (v : Val) : Option Val :=
  if t.reversed then
    (Upd.mbStep 0 (-(t.bytes : Int)) v).bind (Upd.mbStep 1 t.bytes)
  else
    (Upd.mbStep 1 t.bytes v).bind (Upd.mbStep 0 (-(t.bytes : Int)))

theorem advance (p : Nat) (t : Transfer) : applyPair t (start p) = some (start (p+1)) := by
  have fit : t.bytes < 1048576 := t.fit
  have pos := t.pos
  have ne : t.bytes ≠ 0 := by omega
  cases h : t.reversed <;>
    simp [applyPair,h,start,Upd.mbStep,MbState.txOk,MbState.step,ne,fit]

def run : List Transfer → Val → Option Val
  | [],v => some v
  | t::ts,v => (applyPair t v).bind (run ts)

theorem rounds (p : Nat) (ts : List Transfer) :
    run ts (start p) = some (start (p+ts.length)) := by
  induction ts generalizing p with
  | nil => simp [run]
  | cons a ts ih =>
    rw [run,advance,Option.bind_some,ih,List.length_cons]
    congr 2
    omega

end Lachesis.BulkRounds
