module
public import ConvexUnfolding.Nets.TheoremT.ReferenceFaces

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every checker record has an original source or exterior face
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.FacePairs
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT

theorem face_tree_surjective (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (i : Nat) (hi : i<CT.trF (Labels.mesh x) M) :
    ∃ f, f<Ext.nFaces (srcN x) ∧ Labels.faceInTree x M f=i := by
  let m := Labels.mesh x
  let r := traversal m M
  have hi' : i<r.length := by simpa only [CT.trF,CT.trIn,records_length] using hi
  obtain ⟨hlen,_,onto,_⟩ := PropW.BodyView.body_faces Ext.coeffHeight x src hx m (Labels.mesh_from_data x src hx)
  obtain ⟨hbound,hback⟩ := hr.2.2.2.2.2.2.1 i hi'
  rw [hlen] at hbound
  obtain ⟨f,hf,hf'⟩ := onto _ hbound
  refine ⟨f,hf,?_⟩
  change sourceToOrder r (Ext.actIdx (srcN x) f)=i
  rw [hf']; exact hback

theorem checker_face_parts (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (i : Nat) (hi : i<CT.trF (Labels.mesh x) M) :
    (∃ f, f≤2*srcN x ∧ Labels.faceInTree x M f=i) ∨
    (∃ g, g<1797 ∧ exteriorTreeFace x M g=i) := by
  obtain ⟨f,hf,he⟩ := face_tree_surjective x src hx M hr i hi
  by_cases h : f≤2*srcN x
  · exact Or.inl ⟨f,h,he⟩
  · change f<2*srcN x+1798 at hf
    refine Or.inr ⟨f-(2*srcN x+1),by omega,?_⟩
    change Labels.faceInTree x M (f-(2*srcN x+1)+(2*srcN x+1))=i
    rwa [show f-(2*srcN x+1)+(2*srcN x+1)=f by omega]

#print axioms checker_face_parts
end ConvexUnfolding.SectionK.FacePairs
