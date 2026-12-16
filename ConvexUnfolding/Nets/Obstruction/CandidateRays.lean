module

public import ConvexUnfolding.Nets.Obstruction.OneFrame

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The particular frame computed by the existing unfolding checker

For a weakly accepted mask the literal rational candidate supplies a single
fully determined placement for all the vertex-ray tests. The traversal is
inverted both on the faces and on each triangle's corner labels.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.VertexRays

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong

/-- The exact deterministic candidate in the original face and corner labels. -/
def meshCandidate (m : Mesh) (mask : List Bool) : Nat → Triangle Rat :=
  let r := traversal m mask
  originalLayout r (DeterministicTreeChecker.candidate (records m r))

theorem meshCandidate_correct (m : Mesh) (mask : List Bool) (hc : MaskAdapter.check m mask=true) :
    MaskGlued m mask (meshCandidate m mask) ∧
    (∀ f, f<m.faces.length → Develops (meshCandidate m mask f) (faceAt m f).triangle) ∧
    PairwiseDisjoint m.faces.length (meshCandidate m mask) := by
  let r := traversal m mask
  let I := records m r
  let S := DeterministicTreeChecker.candidate I
  obtain ⟨_,hr,_⟩ := (MaskAdapter.check_correct (K:=Rat) m mask).mp hc
  have hrec : DeterministicTreeChecker.check I=true := by
    simp only [MaskAdapter.check,Bool.and_eq_true] at hc
    exact hc.2
  obtain ⟨_,ht,hm,hl⟩ := (DeterministicTreeChecker.check_decompose I).mp hrec
  have hd := ((RationalDevelopmentCertificate.checkLayout_correct _ _).mp hl).2
  refine ⟨(maskGlued_iff_tree m mask r hr _).mpr ?_, ?_, ?_⟩
  · intro i h0 hi
    have hlen : i<r.length := by simpa [I] using hi
    obtain ⟨hp,ha,hb⟩ := ht i h0 hi
    have hpL : DeterministicTreeChecker.parent I i<r.length := Nat.lt_trans hp hlen
    change _ ∧ (orderedLayout r (originalLayout r S) i).a =
        corner (orderedLayout r (originalLayout r S) (DeterministicTreeChecker.parent I i)) _ ∧
      (orderedLayout r (originalLayout r S) i).b =
        corner (orderedLayout r (originalLayout r S) (DeterministicTreeChecker.parent I i)) _
    rw [ordered_original m mask r hr S i hlen,ordered_original m mask r hr S _ hpL]
    exact ⟨hp,ha,hb⟩
  · intro f hf
    obtain ⟨hi,hs⟩ := hr.2.2.2.2.2.2.2.1 f hf
    have hh := hm (sourceToOrder r f) (by simpa [I] using hi)
    rw [face_record m r _ hi,hs] at hh
    have hp := develops_permute (visitAt r (sourceToOrder r f)).order.inverse _ _ hh
    simpa only [meshCandidate,originalLayout,r,I,spatial_inverse] using hp
  · intro f g hf hg hfg
    obtain ⟨hfi,_⟩ := hr.2.2.2.2.2.2.2.1 f hf
    obtain ⟨hgi,_⟩ := hr.2.2.2.2.2.2.2.1 g hg
    have hij : sourceToOrder r f≠sourceToOrder r g :=
      fun h => hfg (route_inverse_injective m mask r hr f g hf hg h)
    exact (disjoint_permute _ _ _ _).mpr (hd _ _ (by simpa [I] using hfi) (by simpa [I] using hgi) hij)

/-- Compare only the four ray pairs in the checker's one fixed frame. -/
theorem vertex_of_candidate_rays (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask))
    (q : Nat → Triangle Rat) (hq : MaskGlued m mask q)
    (hd : ∀ f, f<m.faces.length → Develops (q f) (faceAt m f).triangle)
    (hw : PairwiseDisjoint m.faces.length q)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (hv : PairClasses.VertexGlued m mask f g)
    (hRay : let S := meshCandidate m mask
      ∀ i j : Fin 3, MeshGlue.MeshIdentified m mask (f,i.val) (g,j.val) →
        ∀ u v : Fin 3, u≠i → v≠j → RaysApart (corner (S f) i) (corner (S f) u) (corner (S g) v)) :
    ClosedContact.ContactGlued (q f) (q g) (fun k => MeshGlue.meshGlueB m mask f g k.val) := by
  obtain ⟨hs,hds,hws⟩ := meshCandidate_correct m mask
    ((MaskAdapter.check_correct (K:=Rat) m mask).mpr ⟨hm,hr,q,hq,hd,hw⟩)
  exact mesh_vertex_one_frame m mask hm hr _ q hs hq hds hd hws hw f g hf hg hfg hv hRay

end ConvexUnfolding.SectionJ.VertexRays

#print axioms ConvexUnfolding.SectionJ.VertexRays.vertex_of_candidate_rays
