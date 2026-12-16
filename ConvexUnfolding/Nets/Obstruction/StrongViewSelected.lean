module
public import ConvexUnfolding.Nets.Obstruction.SameAssembly
public import ConvexUnfolding.Nets.Strong.Class1
public import ConvexUnfolding.Nets.TheoremT.ExteriorSupportingLine

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual strong exterior check on one enumerated assembly

The registered X2⁺ computation accepts the selected view when the exterior accepts.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open ConvexUnfolding.SectionH.Reduction.Geometry
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Strong ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionI.Strong.ClosedContact ConvexUnfolding.SectionI.Strong.MeshGlue
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.AssemblyView
noncomputable section

theorem view_selected_strong (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (e : W) (he : extAccOf Assembly.strongExterior x e=true) (l : List (List Nat × List (Nat × Nat)))
    (hl : Ext.asmData (srcN x) e=some l) (d : List Nat × List (Nat × Nat)) (hdl : d∈l) :
    StrongTarget.check (viewMeshA (Labels.mesh x) d.1 d.2).1 (viewMeshA (Labels.mesh x) d.1 d.2).2=true := by
  change extAccOf (Exterior.extWSOf Assembly.x1Program Ext.asmW Assembly.bodyProgram) x e=true at he
  rw [Exterior.extWSOf_meaning Assembly.x1Observation Assembly.x1Program Ext.asmW Assembly.bodyProgram
    Assembly.x1Observation_spec Ext.asmW_spec x src e hx, Bool.and_eq_true] at he
  have h := he.2
  unfold Exterior.accPS at h
  rw [Assembly.body_parse x src hx, Bool.and_eq_true] at h
  have hp := h.2
  simp only at hp
  unfold Exterior.x2Plus at hp
  rw [hl] at hp
  exact List.all_eq_true.mp hp d hdl

#print axioms view_selected_strong
end
end ConvexUnfolding.SectionK.MixedFaces
