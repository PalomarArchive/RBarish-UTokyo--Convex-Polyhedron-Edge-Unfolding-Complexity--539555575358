module
public import ConvexUnfolding.Nets.Obstruction.StrongViewCorners

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An accepted assembly marks a touching checker-record corner

Return both checker records to original face and corner order before applying the view contact theorem. Nondegeneracy forces a corner in the marked convex hull to carry its own mark.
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

theorem record_corner_mark (m : Mesh) (M : W) (hm : MeshValid m) (hr : RouteValid m M (traversal m M))
    (A : List Nat) (R : List (Nat × Nat)) (bounds : ∀ f∈A, f<m.faces.length)
    (vmatch : Restrict.ViewMatches m M A R)
    (checkView : StrongTarget.check (viewMeshA m A R).1 (viewMeshA m A R).2=true)
    (Bod : Nat → Triangle Rat) (unfoldB : Unfolding (CT.trIn m M) Bod)
    (i j : Nat) (hi : i<CT.trF m M) (hj : j<CT.trF m M) (hij : i≠j)
    (hf : FwdB2.mfOf m M i∈A) (hg : FwdB2.mfOf m M j∈A) (k : Fin 3)
    (contact : Closed (Bod j) (corner (Bod i) k)) :
    meshGlueB m M (FwdB2.mfOf m M i) (FwdB2.mfOf m M j) ((visitAt (traversal m M) i).order.index k).val=true := by
  let r := traversal m M
  let q := originalLayout r Bod
  let f := FwdB2.mfOf m M i
  let g := FwdB2.mfOf m M j
  let a := (visitAt r i).order.index k
  have hir : i<r.length := by simpa only [CT.trF,CT.trIn,MaskAdapter.records_length] using hi
  have hjr : j<r.length := by simpa only [CT.trF,CT.trIn,MaskAdapter.records_length] using hj
  have hfg : f≠g := fun eq => hij (route_source_injective m M r hr i j hir hjr eq)
  have unfoldQ := original_mask_unfolding m M hm hr Bod unfoldB
  have c := view_mark_transfer m M hm A R bounds vmatch checkView q unfoldQ f g hf hg hfg
  have pe : corner (Bod i) k=corner (q f) a := by
    calc
      corner (Bod i) k=corner (orderedLayout r q i) k := congrArg (fun t => corner t k) (ordered_original m M r hr Bod i hir).symm
      _=corner (q f) a := corner_permute _ _ _
  have cg : Closed (q g) (corner (q f) a) := by
    rw [←pe]
    apply (Restrict.closed_permute (visitAt r j).order (q g) _).mp
    change Closed (orderedLayout r q j) (corner (Bod i) k)
    rwa [ordered_original m M r hr Bod j hjr]
  have cf : Closed (q f) (corner (q f) a) := by
    apply ExteriorSAT.closed_corner
    rcases CP.fin3 a with h|h|h <;> rw [h] <;> simp [FwdK.corners3,corner]
  exact corner_hull_mark (q f) a (HingeContact.develop_nondegenerate m hm _ f (bounds f hf) (unfoldQ.2.1 f (bounds f hf)))
    _ (c _ cf cg)

#print axioms record_corner_mark
end
end ConvexUnfolding.SectionK.MixedFaces
