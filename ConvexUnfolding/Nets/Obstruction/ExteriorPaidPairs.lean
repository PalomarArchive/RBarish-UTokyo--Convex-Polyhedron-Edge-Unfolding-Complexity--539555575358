module
public import ConvexUnfolding.Nets.Obstruction.PhysicalRowSpecs
public import ConvexUnfolding.Nets.TheoremT.ExteriorCrossCertificate

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The exterior branch on actual checker faces
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs

theorem exterior_paid : ExteriorCrossRows := by
  intro x src e σ β X Lay V C Γ hfwd _ hD _ _ _ m M f g hf hg _ hab hx1
  rcases ExteriorSAT.forward_exterior_certificate x src e σ β hfwd X Lay V C Γ hD hx1 f g hf hg hab with h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

#print axioms exterior_paid
end ConvexUnfolding.SectionK.FacePairs
