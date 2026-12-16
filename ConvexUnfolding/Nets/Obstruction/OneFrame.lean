module

public import ConvexUnfolding.Nets.Obstruction.VertexPairs
public import ConvexUnfolding.Nets.Strong.StrongRestrict
public import ConvexUnfolding.Nets.TheoremT.Overlap

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transport of the four vertex-ray comparisons from one physical development

A single nonoverlapping witness of the same labelled cut tree suffices for
every physical development in the strong endpoint, even when the root
placements differ or are reflected. Face and corner labels stay in the
original mesh during the finite comparisons.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.VertexRays

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation ConvexUnfolding.AffineNormalization
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Strong

/-- Transfer any fixed marked-corner contact test between two weakly accepted
physical realizations of the same mesh and mask. -/
theorem contact_of_one_frame (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask))
    (s t : Nat → Triangle Rat) (hs : MaskGlued m mask s) (ht : MaskGlued m mask t)
    (hds : ∀ f, f<m.faces.length → Develops (s f) (faceAt m f).triangle)
    (hdt : ∀ f, f<m.faces.length → Develops (t f) (faceAt m f).triangle)
    (hws : PairwiseDisjoint m.faces.length s) (hwt : PairwiseDisjoint m.faces.length t)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length)
    (marked : Fin 3 → Bool) (hc : ClosedContact.ContactGlued (s f) (s g) marked) :
    ClosedContact.ContactGlued (t f) (t g) marked := by
  let r := traversal m mask
  let I := records m r
  let S := orderedLayout r s
  let T := orderedLayout r t
  let d := fun i => spatialData (DeterministicTreeChecker.face I i) (DeterministicTreeChecker.area I i)
  have hv : DeterministicTreeChecker.InputValid I := records_valid m mask r hm hr
  obtain ⟨hsm,hsw⟩ := Restrict.layout_facts m mask r hr s hds hws
  obtain ⟨htm,htw⟩ := Restrict.layout_facts m mask r hr t hdt hwt
  have hrm := tree_unique_modulo_isometry I.length hv.1 (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) S T d
    ((maskGlued_iff_tree m mask r hr s).mp hs) ((maskGlued_iff_tree m mask r hr t).mp ht)
    (fun i hi0 hi => (hv.2.2 i hi0 hi).2.1)
    (fun i hi => spatialData_valid _ _ (hv.2.1 i hi).2)
    (fun i hi => (hv.2.1 i hi).2.1)
    (fun i hi => develops_realizes _ _ _ (hsm i hi))
    (fun i hi => develops_realizes _ _ _ (htm i hi)) hsw htw
  let Z := normalize (T 0) (S 0)
  have hface (a : Nat) (ha : a<m.faces.length) : s a=mapTriangle Z (t a) := by
    obtain ⟨hi,hinv⟩ := hr.2.2.2.2.2.2.2.1 a ha
    let i := sourceToOrder r a
    let p := (visitAt r i).order
    have he := hrm.1 i (by simpa [I,i] using hi)
    change permute p (s (visitAt r i).source)=mapTriangle Z (permute p (t (visitAt r i).source)) at he
    rw [hinv, StrictCert.map_permute] at he
    have ep := congrArg (permute p.inverse) he
    simpa only [permute_inverse] using ep
  have hinj (p q : Point Rat) (he : Z p=Z q) : p=q := by
    have h := hrm.2 p q
    change sq (sub (Z p) (Z q))=sq (sub p q) at h
    rw [he,(sub_zero_iff _ _).mpr rfl,(sq_zero_iff _).mpr rfl] at h
    exact (sub_zero_iff _ _).mp ((sq_zero_iff _).mp h.symm)
  rw [hface f hf,hface g hg] at hc
  exact (ClosedContact.contact_map Z (normalize_combination _ _) hinj (t f) (t g) marked).mp hc

/-- Use just one physical frame for all four outgoing-ray comparisons. -/
theorem mesh_vertex_one_frame (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask))
    (s t : Nat → Triangle Rat) (hs : MaskGlued m mask s) (ht : MaskGlued m mask t)
    (hds : ∀ f, f<m.faces.length → Develops (s f) (faceAt m f).triangle)
    (hdt : ∀ f, f<m.faces.length → Develops (t f) (faceAt m f).triangle)
    (hws : PairwiseDisjoint m.faces.length s) (hwt : PairwiseDisjoint m.faces.length t)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length) (hfg : f≠g)
    (hv : PairClasses.VertexGlued m mask f g)
    (hRay : ∀ i j : Fin 3, MeshGlue.MeshIdentified m mask (f,i.val) (g,j.val) →
      ∀ u v : Fin 3, u≠i → v≠j → RaysApart (corner (s f) i) (corner (s f) u) (corner (s g) v)) :
    ClosedContact.ContactGlued (t f) (t g) (fun k => MeshGlue.meshGlueB m mask f g k.val) :=
  contact_of_one_frame m mask hm hr s t hs ht hds hdt hws hwt f g hf hg _
    (mesh_vertex_contact m mask hm s hs hds hws f g hf hg hfg hv hRay)

end ConvexUnfolding.SectionJ.VertexRays

#print axioms ConvexUnfolding.SectionJ.VertexRays.mesh_vertex_one_frame
