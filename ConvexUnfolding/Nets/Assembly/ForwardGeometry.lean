module
public import ConvexUnfolding.Nets.Obstruction.MixedSharedRootPayment
public import ConvexUnfolding.Nets.Obstruction.FanPhysicalClosure

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All accepted forward face pairs in the original weak and strong meshes
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly
open ConvexUnfolding.SectionI

theorem accepted_forward_geometry : Fib.UbForwardSpec mesh weakExterior ∧
    Strong.PairClasses.VertexContactSpec mesh strongExterior ∧
    Strong.PairClasses.UngluedContactSpec mesh strongExterior :=
  SectionK.FacePairs.forward_from_shared_roots SectionK.MixedFaces.shared_root_payment

#print axioms accepted_forward_geometry
end ConvexUnfolding.SectionJ.Assembly
