module

public import ConvexUnfolding.Nets.Body.FixedInitial
public import ConvexUnfolding.Nets.Heights.RefBits

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The quadratic `size_bounds` (assembly)

Module `ConvexUnfolding.Nets.Body.SizeBoundsFinal`, namespace
`ConvexUnfolding.SectionI.Con`.

**Proved:** `size_bounds_quad : SizeBoundsQuadStatement`, i.e.
`∃ c d, ∀ x src o H, parse x = some src → reference H x = some o →
  o.certificate.error + o.certificate.domain + Cv o ≤ c·(|x| + H x)^2 + d`,
from CON's `fixed_part_bound` (`ConvexUnfolding.Nets.Body.FixedInitial`) and SB's `source_part_bound`, `ref_bits_bound`
(`ConvexUnfolding.Nets.Heights.SourceFacets`, `ConvexUnfolding.Nets.Heights.RefBits`) through `size_bounds_quad_of_split`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Con

/-- **Quadratic `size_bounds`.** -/
theorem size_bounds_quad : SizeBoundsQuadStatement := by
  obtain ⟨cC,dC,hbits⟩ := SizeBounds.ref_bits_bound
  exact size_bounds_quad_of_split _ _ _ _ _ _ cC dC fixed_part_bound SizeBounds.source_part_bound hbits

end ConvexUnfolding.SectionI.Con
