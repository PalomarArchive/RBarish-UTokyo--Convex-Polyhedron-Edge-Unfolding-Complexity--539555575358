module
public import ConvexUnfolding.Nets.Tables.ReliefBaseReflections
public import ConvexUnfolding.Nets.Tables.ReliefCoarseTransfer
/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Bounds for the raw gradients and their seven orthogonal images
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT.SourcePhase

private theorem column_sums : ∀ j : Fin 7,
    (colA j).1.abs+(colB j).1.abs≤3/2 ∧ (colA j).2.abs+(colB j).2.abs≤3/2 := by decide +kernel

theorem rotate_coarse_box (j : Fin 7) (p : Q2) (m : Rat) (hm : 0≤m) (h : Box p m) :
    Box (rotateGradient j p) (m*(3/2)) := by
  have once (a b : Rat) (hs : a.abs+b.abs≤3/2) : Bounded (p.1*a+p.2*b) (m*(3/2)) := by
    have h1 := bounded_mul _ _ _ _ h.1 (show Bounded a a.abs from ⟨neg_abs_le _,le_abs _⟩)
    have h2 := bounded_mul _ _ _ _ h.2 (show Bounded b b.abs from ⟨neg_abs_le _,le_abs _⟩)
    apply bounded_mono _ _ _ (bounded_add _ _ _ _ h1 h2)
    have h3 := Rat.mul_le_mul_of_nonneg_left hs hm
    grind
  have hs := column_sums j
  exact ⟨once _ _ hs.1,once _ _ hs.2⟩

#print axioms rotate_coarse_box
end ConvexUnfolding.SectionK.ReliefPackets
