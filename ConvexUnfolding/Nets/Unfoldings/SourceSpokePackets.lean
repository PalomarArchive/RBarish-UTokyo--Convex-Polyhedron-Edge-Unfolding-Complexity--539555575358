module
public import ConvexUnfolding.Nets.Fibers.BadEdge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Components below a cut source spoke in the forward mask

The nine-bit routing at one triple determines all source vertices that lie
below a cut to root zero or one. A component is either the one vertex at
the spoke or that vertex together with its immediate predecessor.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionI.Fib

theorem read_block (ss bs : List Bool) (hlen : bs.length=ss.length) (t j : Nat)
    (ht : t<ss.length) (hj : j<9) :
    bit (srcWord ss bs) (9*t+j)=(goodBlock (ss.getD t false) (bs.getD t false)).getD j false := by
  induction ss generalizing t bs with
  | nil => simp at ht
  | cons s ss ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      cases t with
      | zero => simpa only [srcWord,Nat.mul_zero,Nat.zero_add,List.getD_cons_zero] using
          bit_goodBlock s b (srcWord ss bs) j hj
      | succ t =>
        have h := ih bs (by simpa using hlen) t (by simpa using ht)
        rw [srcWord,show 9*(t+1)+j=9+(9*t+j) by omega,←bit_drop,goodBlock_drop]
        simpa only [List.getD_cons_succ] using h

private theorem neighborhood (s b : Bool) (j r : Fin 3) (hr : r.val<2) :
    let B := goodBlock s b
    B.getD (3*j.val+1+r.val) false=false →
      B.getD (3*j.val+1+(1-r.val)) false=true ∧
      (j.val+1<3 → B.getD (3*(j.val+1)) false=true) ∧
      (B.getD (3*j.val) false=true ∨
        0<j.val ∧ B.getD (3*(j.val-1)) false=true ∧
        B.getD (3*(j.val-1)+1) false=true ∧ B.getD (3*(j.val-1)+2) false=true) := by
  have hj : j=0 ∨ j=1 ∨ j=2 := by omega
  have hr' : r=0 ∨ r=1 := by omega
  rcases hj with rfl|rfl|rfl <;> rcases hr' with rfl|rfl <;> cases s <;> cases b <;> decide

theorem packet_bits (ss bs : List Bool) (hlen : bs.length=ss.length) (i r : Nat)
    (hi : i<3*ss.length) (hr : r<2) (hc : bit (srcWord ss bs) (3*i+1+r)=false) :
    let S := srcWord ss bs
    bit S (3*i+1+(1-r))=true ∧
      (i+1<3*ss.length → bit S (3*(i+1))=true) ∧
      (bit S (3*i)=true ∨ 0<i ∧ bit S (3*(i-1))=true ∧
        bit S (3*(i-1)+1)=true ∧ bit S (3*(i-1)+2)=true) := by
  intro S
  let t := i/3
  let j := i%3
  let B := goodBlock (ss.getD t false) (bs.getD t false)
  have hj : j<3 := Nat.mod_lt _ (by decide)
  have ei : i=3*t+j := by dsimp [t,j]; omega
  have ht : t<ss.length := by omega
  have get (n : Nat) (hn : n<9) : bit S (9*t+n)=B.getD n false := read_block ss bs hlen t n ht hn
  rw [show 3*i+1+r=9*t+(3*j+1+r) by omega,get _ (by omega)] at hc
  obtain ⟨other,next,prev⟩ := neighborhood (ss.getD t false) (bs.getD t false) ⟨j,hj⟩ ⟨r,by omega⟩ hr hc
  refine ⟨?_,?_,?_⟩
  · rw [show 3*i+1+(1-r)=9*t+(3*j+1+(1-r)) by omega,get _ (by omega)]
    exact other
  · intro hn
    by_cases h : j+1<3
    · rw [show 3*(i+1)=9*t+(3*(j+1)) by omega,get _ (by omega)]
      exact next h
    · have nn := read_block ss bs hlen (t+1) 0 (by omega) (by decide)
      rw [show 3*(i+1)=9*(t+1)+0 by omega,nn]
      cases ss.getD (t+1) false <;> cases bs.getD (t+1) false <;> rfl
  · rcases prev with h|⟨hj0,ha,hb,hd⟩
    · left
      rw [show 3*i=9*t+3*j by omega,get _ (by omega)]
      exact h
    · right
      change 0<j at hj0
      have hp : i-1=3*t+(j-1) := by omega
      refine ⟨by omega,?_,?_,?_⟩
      · rw [show 3*(i-1)=9*t+3*(j-1) by omega,get _ (by omega)]
        exact ha
      · rw [show 3*(i-1)+1=9*t+(3*(j-1)+1) by omega,get _ (by omega)]
        exact hb
      · rw [show 3*(i-1)+2=9*t+(3*(j-1)+2) by omega,get _ (by omega)]
        exact hd

theorem source_neighbors {N i w : Nat} (hi : i<N) (hw : w∈DS.nbS N (285+i)) :
    w=DS.prevS (285+i) ∨ w=0 ∨ w=1 ∨ i+1<N ∧ w=285+i+1 := by
  by_cases h : i+1<N
  · rw [BE.nbS_int N i h] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    grind
  · rw [BE.nbS_last N i (by omega)] at hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    grind

theorem spoke_boundary_info (N : Nat) (mask ss bs : List Bool) (hlen : bs.length=ss.length)
    (hN : N=3*ss.length) (hw : BE.SW N mask=srcWord ss bs)
    (i r : Nat) (hi : i<N) (hr : r<2) (cut : bit (BE.SW N mask) (3*i+1+r)=false) :
    ∃ l : List Nat, (l=[285+i] ∧ bit (BE.SW N mask) (3*i)=true ∨ 0<i ∧ l=[285+(i-1),285+i]) ∧
      ∀ z∈l, ∀ w∈DS.nbS N z, w∉l → ¬(z=285+i ∧ w=r) → ¬MC.Kmask N mask z w := by
  have h := packet_bits ss bs hlen i r (by omega) hr (hw ▸ cut)
  rw [←hw] at h
  obtain ⟨other,next,prev⟩ := h
  have hiRoot (w : Nat) (hroot : w=0 ∨ w=1) (hwr : w≠r) : ¬MC.Kmask N mask (285+i) w := by
    rcases hroot with rfl|rfl
    · have hr1 : r=1 := by omega
      exact BE.x0_ok N mask i hi (by simpa only [hr1] using other)
    · have hr0 : r=0 := by omega
      apply BE.x1_ok N mask i hi
      simpa only [hr0,Nat.sub_zero,show 3*i+1+1=3*i+2 by omega] using other
  have top (w : Nat) (hm : w∈DS.nbS N (285+i)) (hwr : w≠r)
      (hprev : w=DS.prevS (285+i) → ¬MC.Kmask N mask (285+i) w) : ¬MC.Kmask N mask (285+i) w := by
    rcases source_neighbors hi hm with ha|ha|ha|⟨hn,rfl⟩
    · exact hprev ha
    · exact hiRoot w (Or.inl ha) hwr
    · exact hiRoot w (Or.inr ha) hwr
    · exact BE.rung_ok' N mask i hn (next (by omega))
  rcases prev with hprev|⟨hip,lo,zero,one⟩
  · refine ⟨[285+i],Or.inl ⟨rfl,hprev⟩,?_⟩
    intro z hz w hm _ he
    obtain rfl := List.mem_singleton.mp hz
    exact top w hm (fun h => he ⟨rfl,h⟩) (fun h => h ▸ BE.rung_ok N mask i hi hprev)
  · refine ⟨[285+(i-1),285+i],Or.inr ⟨hip,rfl⟩,?_⟩
    intro z hz w hm hout he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz hout
    have hpar : DS.prevS (285+i)=285+(i-1) := by unfold DS.prevS; split <;> omega
    rcases hz with rfl|rfl
    · rcases source_neighbors (show i-1<N by omega) hm with ha|ha|ha|⟨_,ha⟩
      · rw [ha]; exact BE.rung_ok N mask (i-1) (by omega) lo
      · rw [ha]; exact BE.x0_ok N mask (i-1) (by omega) zero
      · rw [ha]; exact BE.x1_ok N mask (i-1) (by omega) one
      · exact False.elim (hout (Or.inr (by omega)))
    · exact top w hm (fun h => he ⟨rfl,h⟩) (fun h => False.elim (hout (Or.inl (h.trans hpar))))

theorem spoke_boundary (N : Nat) (mask ss bs : List Bool) (hlen : bs.length=ss.length)
    (hN : N=3*ss.length) (hw : BE.SW N mask=srcWord ss bs)
    (i r : Nat) (hi : i<N) (hr : r<2) (cut : bit (BE.SW N mask) (3*i+1+r)=false) :
    ∃ l : List Nat, (l=[285+i] ∨ 0<i ∧ l=[285+(i-1),285+i]) ∧
      ∀ z∈l, ∀ w∈DS.nbS N z, w∉l → ¬(z=285+i ∧ w=r) → ¬MC.Kmask N mask z w := by
  obtain ⟨l,h,he⟩ := spoke_boundary_info N mask ss bs hlen hN hw i r hi hr cut
  exact ⟨l,h.imp And.left id,he⟩

#print axioms spoke_boundary
end ConvexUnfolding.SectionK.SourceSpokes
