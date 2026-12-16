module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokePackets

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Four sectors around a vertex of the source column

The four sectors are left above, right above, right below, left below.
When the vertex is last the last two sectors denote the same base face.
If two sectors have no path of retained hinges, one is the triangle
isolated by the incoming rung and its spoke to an active root.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.ConnectedDevelopment

def sectorBit (S : List Bool) (N i d : Nat) : Bool :=
  if d=0 then bit S (3*i)
  else if d=1 then bit S (3*i+2)
  else if d=2 then if i+1<N then bit S (3*(i+1)) else true
  else bit S (3*i+1)

def blockArc (s b : Bool) (j d : Nat) : Bool :=
  let B := goodBlock s b
  if d=0 then B.getD (3*j) false
  else if d=1 then B.getD (3*j+2) false
  else if d=2 then B.getD (3*(j+1)) true
  else B.getD (3*j+1) false

def forwardArc (edge : Nat → Bool) (a b : Nat) :=
  (List.range ((b+4-a)%4)).all (fun k => edge ((a+k)%4))

theorem block_sector_cases (s b : Bool) (j : Fin 3) (a c : Fin 4) :
    let E := blockArc s b j.val
    forwardArc E a.val c.val=true ∨ forwardArc E c.val a.val=true ∨
    ∃ r : Fin 2, E 0=false ∧ E (if r.val=0 then 3 else 1)=false ∧ (a.val=r.val ∨ c.val=r.val) := by
  revert s b j a c
  decide +kernel

theorem sector_binding (ss bs : List Bool) (hlen : bs.length=ss.length) (i : Nat) (hi : i<3*ss.length)
    (d : Nat) :
    sectorBit (srcWord ss bs) (3*ss.length) i d=blockArc (ss.getD (i/3) false)
      (bs.getD (i/3) false) (i%3) d := by
  let t := i/3
  let j := i%3
  let B := goodBlock (ss.getD t false) (bs.getD t false)
  have ei : i=3*t+j := by dsimp [t,j]; omega
  have hj : j<3 := Nat.mod_lt _ (by decide)
  have ht : t<ss.length := by omega
  have get (k : Nat) (hk : k<9) : bit (srcWord ss bs) (9*t+k)=B.getD k false := read_block ss bs hlen t k ht hk
  unfold sectorBit blockArc
  split
  · exact (show 3*i=9*t+3*j by omega) ▸ get (3*j) (by omega)
  · split
    · exact (show 3*i+2=9*t+(3*j+2) by omega) ▸ get (3*j+2) (by omega)
    · split
      · by_cases h : j+1<3
        · rw [ite_eq_left (show i+1<3*ss.length by omega),show 3*(i+1)=9*t+3*(j+1) by omega,get _ (by omega)]
          change B.getD (3*(j+1)) false=B.getD (3*(j+1)) true
          have hn : (3*(j+1))<B.length := by dsimp [B]; rw [goodBlock,block_length]; omega
          simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,Option.getD_some]
        · have eq : j=2 := by omega
          have hB : B.getD (3*(j+1)) true=true := by
            have len : B.length=9 := by dsimp [B]; exact block_length _ _ _ _ _
            simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : B.length≤3*(j+1)),Option.getD_none]
          change (if i+1<3*ss.length then _ else _)=B.getD (3*(j+1)) true
          rw [hB]
          split
          next hs =>
            rw [show 3*(i+1)=9*(t+1)+0 by omega,read_block ss bs hlen (t+1) 0 (by omega) (by decide)]
            cases ss.getD (t+1) false <;> cases bs.getD (t+1) false <;> rfl
          next => rfl
      · exact (show 3*i+1=9*t+(3*j+1) by omega) ▸ get (3*j+1) (by omega)

theorem sector_cases (ss bs : List Bool) (hlen : bs.length=ss.length) (N i : Nat) (hN : N=3*ss.length)
    (hi : i<N) (a c : Fin 4) :
    let E := sectorBit (srcWord ss bs) N i
    forwardArc E a.val c.val=true ∨ forwardArc E c.val a.val=true ∨
      ∃ r : Fin 2, bit (srcWord ss bs) (3*i)=false ∧ bit (srcWord ss bs) (3*i+1+r.val)=false ∧
        (a.val=r.val ∨ c.val=r.val) := by
  intro E
  let B := blockArc (ss.getD (i/3) false) (bs.getD (i/3) false) (i%3)
  have he : E=B := funext (fun d => by dsimp only [E,B]; rw [hN]; exact sector_binding ss bs hlen i (by omega) d)
  have h := block_sector_cases (ss.getD (i/3) false) (bs.getD (i/3) false) ⟨i%3,Nat.mod_lt _ (by decide)⟩ a c
  change forwardArc B _ _=true ∨ forwardArc B _ _=true ∨ _ at h
  rcases h with h|h|⟨r,h0,hr,hac⟩
  · left; rwa [he]
  · right; left; rwa [he]
  · right; right
    change B 0=false at h0
    change B (if r.val=0 then 3 else 1)=false at hr
    rw [←he] at h0 hr
    refine ⟨r,h0,?_,hac⟩
    have rr : r=0 ∨ r=1 := by omega
    rcases rr with rfl|rfl
    · exact hr
    · exact hr

theorem arc_reach (R : Nat → Nat → Prop) (v : Nat → Nat) (E : Nat → Bool) (a b : Fin 4)
    (hedge : ∀ d, d<4 → E d=true → R (v d) (v ((d+1)%4)))
    (hwalk : forwardArc E a.val b.val=true) : Reach R (v a.val) (v b.val) := by
  let n := (b.val+4-a.val)%4
  have ha : a.val%4=a.val := Nat.mod_eq_of_lt a.isLt
  have hb : (a.val+n)%4=b.val := by dsimp [n]; omega
  have walk (k : Nat) (hk : k≤n) : Reach R (v a.val) (v ((a.val+k)%4)) := by
    induction k with
    | zero => rw [Nat.add_zero,ha]; exact .refl
    | succ k ih =>
      have hmem : k∈List.range n := List.mem_range.mpr (by omega)
      have hd := List.all_eq_true.mp hwalk k hmem
      have step := hedge ((a.val+k)%4) (Nat.mod_lt _ (by decide)) hd
      rw [show (((a.val+k)%4)+1)%4=(a.val+(k+1))%4 by omega] at step
      exact reach_trans (ih (by omega)) (reach_single step)
  rw [←hb]
  exact walk n (by omega)

#print axioms sector_cases
#print axioms arc_reach
end ConvexUnfolding.SectionK.SourceSpokes
