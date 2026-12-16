module
public import ConvexUnfolding.Nets.TheoremT.MixedAxisAlgebra
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

All possible supporting sides of the bottom source cap and a lower
exterior sector. Four of the six sides have a strictly wrong vertex. The
two remaining directed sides put every nonroot source corner strictly
above them and have uniformly positive projection along source spokes.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionK.SourceSpokes

def bottomFaces (r : Nat) : List Nat :=
  if r=0 then [0,1,2,3,4,5,6,7,140] else [140,144,145,146,147,148,149,150,151]

def lowerEdge (r g : Nat) : Nat := if r=0 ∨ g=140 then 2 else 0

def capColumn (i : Nat) := site (at3 (shape 4) i)
def fixedColumn (g i : Nat) := extPt 6 (at3 (tabLabels g) i)
def fromSide (g c i : Nat) := if c=0 then capColumn i else fixedColumn g i
def acrossSide (g c i : Nat) := if c=0 then fixedColumn g i else capColumn i
def corner3 : List Nat := [0,1,2]

def lowerReject (g c i : Nat) : Bool :=
  let a := fromSide g c i
  let b := fromSide g c ((i+1)%3)
  corner3.any (fun j => positive (testLine a b a (acrossSide g c j)))

def goodSupport (r g c i : Nat) : Prop :=
  (c=0 ∧ i=0) ∨ (c=1 ∧ i=lowerEdge r g)
instance (r g c i : Nat) : Decidable (goodSupport r g c i) := by unfold goodSupport; infer_instance

def lowerAxisVector (g c i : Nat) : Rat × Rat :=
  sub (point (fromSide g c ((i+1)%3)) 0 0) (point (fromSide g c i) 0 0)

def onSourceSide (c : Nat) : Rat := if c=0 then 1 else -1

def lowerDot (r g c i : Nat) (y : Rat) :=
  rootSign r*onSourceSide c*dot (lowerAxisVector g c i) (sub (1/2,y) (rootPoint r))

def lowerSupport (r g c i : Nat) : Bool :=
  let a := fromSide g c i
  let b := fromSide g c ((i+1)%3)
  [2,3,4,5].all (fun j => positive (signLine (c==0) (testLine a b a (site j)))) &&
    decide (1/32≤lowerDot r g c i centerY ∧ 1/32≤lowerDot r g c i (centerY-centerY/1000000) ∧
      orient (point a 0 0) (point b 0 0) (rootPoint r)=0)

def lowerCheck (r g : Nat) : Bool := [0,1].all (fun c => corner3.all (fun i =>
  if goodSupport r g c i then lowerSupport r g c i else lowerReject g c i))

set_option maxRecDepth 8192 in
theorem lower_table (r g : Nat) (hr : r<2) (hg : g∈bottomFaces r) : lowerCheck r g=true := by
  have h : r=0 ∨ r=1 := by omega
  rcases h with rfl|rfl
  · exact List.all_eq_true.mp (by decide +kernel : (bottomFaces 0).all (lowerCheck 0)=true) g hg
  · exact List.all_eq_true.mp (by decide +kernel : (bottomFaces 1).all (lowerCheck 1)=true) g hg

theorem lower_candidate (r g c i : Nat) (hr : r<2) (hg : g∈bottomFaces r) (hc : c<2) (hi : i<3) :
    (goodSupport r g c i ∧ lowerSupport r g c i=true) ∨
      (¬goodSupport r g c i ∧ lowerReject g c i=true) := by
  have hm : c∈[0,1] := by simp; omega
  have hn : i∈corner3 := by simp [corner3]; omega
  have h := List.all_eq_true.mp (List.all_eq_true.mp (lower_table r g hr hg) c hm) i hn
  by_cases ok : goodSupport r g c i
  · exact Or.inl ⟨ok,by simpa only [if_pos ok] using h⟩
  · exact Or.inr ⟨ok,by simpa only [if_neg ok] using h⟩

theorem lower_rejects (g c i : Nat) (h : lowerReject g c i=true) (u v : Rat)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) :
    ∃ j, j∈corner3 ∧ 0<orient (point (fromSide g c i) u v)
      (point (fromSide g c ((i+1)%3)) u v) (point (acrossSide g c j) u v) := by
  obtain ⟨j,hj,hrow⟩ := List.any_eq_true.mp h
  have z := comparison_positive true _ _ _ _ hrow u v hu hv
  exact ⟨j,hj,by simpa only [ite_true,Rat.one_mul,compare,orient] using z⟩

theorem lower_separates_column (r g c i j : Nat) (h : lowerSupport r g c i=true)
    (hj : j∈[2,3,4,5]) (u v : Rat) (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1) :
    0<onSourceSide c*orient (point (fromSide g c i) u v)
      (point (fromSide g c ((i+1)%3)) u v) (point (site j) u v) := by
  have hrow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 j hj
  have z := comparison_positive (c==0) _ _ _ _ hrow u v hu hv
  simpa only [onSourceSide,beq_iff_eq,compare,orient] using z

theorem lower_projection_column (r g c i : Nat) (h : lowerSupport r g c i=true)
    (w : Rat) (hw : 0≤w ∧ w≤1) :
    1/32≤lowerDot r g c i (centerY-centerY/1000000+(centerY/1000000)*w) := by
  have ht : 1/32≤lowerDot r g c i centerY ∧
      1/32≤lowerDot r g c i (centerY-centerY/1000000) := by
    have all := _root_.of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
    exact ⟨all.1,all.2.1⟩
  have affine : lowerDot r g c i (centerY-centerY/1000000+(centerY/1000000)*w)=
      w*lowerDot r g c i centerY+(1-w)*lowerDot r g c i (centerY-centerY/1000000) := by
    simp only [lowerDot,sub,dot]
    grind only
  have p := Rat.mul_le_mul_of_nonneg_left ht.1 hw.1
  have q := Rat.mul_le_mul_of_nonneg_left ht.2 (show 0≤1-w by grind only)
  rw [affine]
  grind only

#print axioms lower_candidate
#print axioms lower_separates_column
#print axioms lower_projection_column
end ConvexUnfolding.SectionK.MixedFaces
