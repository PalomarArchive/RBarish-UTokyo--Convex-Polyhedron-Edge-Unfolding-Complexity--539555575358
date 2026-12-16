module
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairDispatch
public import ConvexUnfolding.Nets.TheoremT.MixedPairRecords

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Dispatch on actual source, exterior and mixed face records
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs

theorem physical_cross_from_parts (roots : SharedRootRows) (outer : ExteriorCrossRows) :
    PhysicalCrossPairs :=
  dispatch_physical_pairs MixedFaces.forward_mixed_pair roots outer

#print axioms physical_cross_from_parts
end ConvexUnfolding.SectionK.FacePairs
