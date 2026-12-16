module
public import ConvexUnfolding.Nets.Unfoldings.SourcePairAxes
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Radial supporting sides at a source root

All lower corners are strictly outside that oriented side except the
root itself and the shared column corner of two consecutive levels.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.MaskPermutation ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionJ.Development.SourceFlat
open ConvexUnfolding.SectionJ.Labels
open ConvexUnfolding.SectionK.SourcePairs

def rootEnd (r : Nat) : Fin 3 := if r=0 then 1 else 0
def radialStart (r : Nat) : Fin 3 := if r=0 then 1 else 2
def radialEnd (r : Nat) : Fin 3 := if r=0 then 2 else 0

theorem support_labels (N r a : Nat) (hr : r<2) (ha : a<N) :
    let f := sideFace N r a
    label N f (rootEnd r)=r ∧ label N f 2=285+a ∧
    ((radialStart r=rootEnd r ∧ radialEnd r=2) ∨ (radialEnd r=rootEnd r ∧ radialStart r=2)) := by
  intro f
  have hh : r=0 ∨ r=1 := by omega
  rcases hh with rfl|rfl
  · simp only [f,sideFace,ha,ite_true,Nat.add_zero,label,gen_left N a ha]
    exact ⟨rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · simp only [f,sideFace,ha,ite_true,label,gen_right N a ha]
    exact ⟨rfl,rfl,Or.inr ⟨rfl,rfl⟩⟩

theorem radial_vector (N r a : Nat) (P : Nat → Point Rat) (hr : r<2) (ha : a<N)
    (w : Point Rat) :
    let A := face N P (sideFace N r a)
    det (sub (corner A (radialEnd r)) (corner A (radialStart r))) w=
      rootSign r*det (sub (P (285+a)) (P r)) w := by
  intro A
  have hh : r=0 ∨ r=1 := by omega
  rcases hh with rfl|rfl
  · simp only [A,sideFace,ha,ite_true,Nat.add_zero,face_left N P a ha,rootSign,Rat.one_mul]
    rfl
  · simp only [A,sideFace,ha,ite_true,face_right N P a ha]
    change det (sub (P 1) (P (285+a))) w=(-1:Rat)*det (sub (P (285+a)) (P 1)) w
    unfold det sub; grind

theorem radial_side (N r a : Nat) (P : Nat → Point Rat) (hr : r<2) (ha : a<N)
    (w : Point Rat) :
    let A := face N P (sideFace N r a)
    orient (corner A (radialStart r)) (corner A (radialEnd r)) w=
      rootSign r*det (sub (P (285+a)) (P r)) (sub w (P r)) := by
  intro A
  have hh : r=0 ∨ r=1 := by omega
  rcases hh with rfl|rfl
  · simp only [A,sideFace,ha,ite_true,Nat.add_zero,face_left N P a ha,rootSign,Rat.one_mul]; rfl
  · simp only [A,sideFace,ha,ite_true,face_right N P a ha]
    change orient (P (285+a)) (P 1) w=(-1:Rat)*det (sub (P (285+a)) (P 1)) (sub w (P 1))
    unfold orient det sub; grind

theorem radial_lower (N r a b : Nat) (P : Nat → Point Rat) (hr : r<2) (hab : a<b) (hb : b≤N)
    (h0 : P 0=(0,0)) (h1 : P 1=(1,0))
    (hs : ∀ i, i<N → ∃ u v : Rat, P (prevLabel i)=(1/2,u) ∧ P (285+i)=(1/2,v) ∧ 0<v ∧ v<u)
    (k : Fin 3) :
    let A := face N P (sideFace N r a)
    let B := face N P (sideFace N r b)
    let z := label N (sideFace N r b) k
    orient (corner A (radialStart r)) (corner A (radialEnd r)) (corner B k)<0 ∨
      z=r ∨ b=a+1 ∧ z=285+a := by
  intro A B z
  have ha : a<N := by omega
  obtain ⟨_,v,_,hv,hv0,_⟩ := hs a ha
  have shape : z=r ∨ z=1-r ∨ ∃ j, a≤j ∧ j<N ∧ (j=a → b=a+1) ∧ z=285+j := by
    have hprev : prevLabel b=285+(b-1) := by
      have h : b=(b-1)+1 := by omega
      conv => lhs; rw [h,prev_next]
    have r01 : r=0 ∨ r=1 := by omega
    by_cases hlt : b<N
    · have prv : ∃ j, a≤j ∧ j<N ∧ (j=a → b=a+1) ∧ prevLabel b=285+j :=
        ⟨b-1,by omega,by omega,by omega,hprev⟩
      have cur : ∃ j, a≤j ∧ j<N ∧ (j=a → b=a+1) ∧ 285+b=285+j :=
        ⟨b,by omega,hlt,by omega,rfl⟩
      rcases r01 with rfl|rfl
      · simp only [z,sideFace,hlt,ite_true,Nat.add_zero,label,gen_left N b hlt]
        rcases fin3_cases k with rfl|rfl|rfl
        · exact Or.inr (Or.inr prv)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr cur)
      · simp only [z,sideFace,hlt,ite_true,label,gen_right N b hlt]
        rcases fin3_cases k with rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr prv)
        · exact Or.inr (Or.inr cur)
    · have he : b=N := by omega
      have cur : ∃ j, a≤j ∧ j<N ∧ (j=a → b=a+1) ∧ 284+N=285+j :=
        ⟨N-1,by omega,by omega,by omega,by omega⟩
      rcases r01 with rfl|rfl <;> simp only [z,sideFace,hlt,ite_false,label,gen_base N (by omega)] <;>
        rcases fin3_cases k with rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr cur)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr cur)
  have hh := radial_side N r a P hr ha (corner B k)
  change orient (corner A (radialStart r)) (corner A (radialEnd r)) (corner B k)=_ at hh
  rw [show corner B k=P z from corner_face N P _ k,hv] at hh
  rw [show corner B k=P z from corner_face N P _ k]
  rcases shape with h|h|⟨j,haj,hj,he,hl⟩
  · exact Or.inr (Or.inl h)
  · left
    rw [hh,h]
    have r01 : r=0 ∨ r=1 := by omega
    rcases r01 with rfl|rfl <;> simp [rootSign,h0,h1,det,sub] <;> grind
  · by_cases eq : a=j
    · exact Or.inr (Or.inr ⟨he eq.symm,by rw [hl,eq]⟩)
    · left
      obtain ⟨_,w,_,hw,_,_⟩ := hs j hj
      have low := source_column_order N P hs (i:=a) (j:=j) (by omega) hj
      rw [hv,hw] at low
      rw [hh,hl,hw]
      have r01 : r=0 ∨ r=1 := by omega
      rcases r01 with rfl|rfl <;> simp [rootSign,h0,h1,det,sub] <;> grind

#print axioms radial_lower
end ConvexUnfolding.SectionK.SourceSpokes
