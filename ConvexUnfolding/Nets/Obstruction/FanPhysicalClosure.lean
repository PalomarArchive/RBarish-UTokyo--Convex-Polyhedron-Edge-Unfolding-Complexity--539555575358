module

public import ConvexUnfolding.Nets.Obstruction.UniversalFans
public import ConvexUnfolding.Nets.Obstruction.ExteriorPaidPairs
public import ConvexUnfolding.Nets.Obstruction.PhysicalPairCases

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Original forward geometry from the shared-root and exterior pair certificates
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs

open ConvexUnfolding.SectionI ConvexUnfolding.SectionJ

theorem forward_from_physical_parts (roots : SharedRootRows) (outer : ExteriorCrossRows) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior ∧
      Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior ∧
      Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior := by
  have covered := physical_cross_from_parts roots outer
  exact ⟨weak_from_physical covered SharedCoverage.universal_weak_fans,
    SharedCoverage.universal_vertex_contacts,unglued_from_physical covered⟩

theorem forward_from_shared_roots (roots : SharedRootRows) :
    SectionI.Fib.UbForwardSpec Assembly.mesh Assembly.weakExterior ∧
      Strong.PairClasses.VertexContactSpec Assembly.mesh Assembly.strongExterior ∧
      Strong.PairClasses.UngluedContactSpec Assembly.mesh Assembly.strongExterior :=
  forward_from_physical_parts roots exterior_paid

end ConvexUnfolding.SectionK.FacePairs

#print axioms ConvexUnfolding.SectionK.FacePairs.forward_from_shared_roots
