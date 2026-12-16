module

public import ConvexUnfolding.Nets.Canonical.Parts
public import ConvexUnfolding.Nets.Canonical.Separation
public import ConvexUnfolding.Nets.Canonical.TriangleBinding

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Unconditional flat checks for the canonical exterior

The four inherited finite obligations are now discharged: cross-pair box
separation, the six lower-component vertex lists, the exact triangle-coordinate
binding, and the three-tree component check. This is precisely `FlatE0Checks`.
First-order contact acceptance and actual W geometry remain separate obligations.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

/-- All finite flat-layout hypotheses of inherited canonical X1 are proved. -/
theorem flat_e0 : ConvexUnfolding.SectionI.CanB.FlatE0Checks :=
  ⟨separation_core, verts_ok, triangles_ok, parts_ok⟩

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.flat_e0
