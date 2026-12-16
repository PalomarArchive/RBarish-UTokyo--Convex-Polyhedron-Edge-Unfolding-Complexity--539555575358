module

public import ConvexUnfolding.Nets.Obstruction.RecordSeparation
public import ConvexUnfolding.Nets.Unfoldings.AcceptedUnfolding
public import ConvexUnfolding.Nets.Fibers.ReferenceData
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strict forward row certificates in every accepted physical development

The query development can use any root frame and the original stored corner
orders. The same root isometry transports both faces to the checker records.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.StrictRows

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate ConvexUnfolding.AffineNormalization
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib

/-- If two records in an unfolding have disjoint closures, the same two mesh
faces have disjoint closures in every weakly valid development of this mask. -/
theorem record_pair_in_mesh (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask)) (f g : Nat)
    (hf : f < m.faces.length) (hg : g < m.faces.length)
    (q : Nat → Triangle Rat) (hglue : MaskGlued m mask q)
    (hdev : ∀ i, i < m.faces.length → Develops (q i) (faceAt m i).triangle)
    (hdis : PairwiseDisjoint m.faces.length q) (X0 : Nat → Triangle Rat)
    (hu : Unfolding (CT.trIn m mask) X0)
    (hsep : ∀ p, Closed (X0 (sourceToOrder (traversal m mask) f)) p →
      Closed (X0 (sourceToOrder (traversal m mask) g)) p → False) :
    ∀ p, Closed (q f) p → Closed (q g) p → False := by
  let r := traversal m mask
  let I := records m r
  let R := orderedLayout r q
  let d := fun i => spatialData (DeterministicTreeChecker.face I i) (DeterministicTreeChecker.area I i)
  have hv : DeterministicTreeChecker.InputValid I := records_valid m mask r hm hr
  have hcheck := (MaskAdapter.check_correct (K:=Rat) m mask).mpr ⟨hm, hr, q, hglue, hdev, hdis⟩
  have hrec : DeterministicTreeChecker.check I = true := by
    simp only [MaskAdapter.check,Bool.and_eq_true] at hcheck
    exact hcheck.2
  have hU : Unfolding I R := ordered_unfolding m mask r hm hr q
    ⟨hglue, hdev, Development.mask_opposite_of_disjoint m mask hm q hglue hdev hdis⟩
  have hroot := tree_unique_modulo_isometry I.length hv.1 (DeterministicTreeChecker.parent I)
    (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) X0 R d hu.1 hU.1
    (fun i hi0 hi => (hv.2.2 i hi0 hi).2.1)
    (fun i hi => spatialData_valid _ _ (hv.2.1 i hi).2)
    (fun i hi => (hv.2.1 i hi).2.1)
    (fun i hi => develops_realizes _ _ _ (hu.2.1 i hi))
    (fun i hi => develops_realizes _ _ _ (hU.2.1 i hi))
    (disjoint_of_check I hrec X0 hu) (disjoint_of_check I hrec R hU)
  let Z := normalize (R 0) (X0 0)
  have hface (h : Nat) (hh : h<m.faces.length) (p : Point Rat) (hp : Closed (q h) p) :
      Closed (X0 (sourceToOrder r h)) (Z p) := by
    obtain ⟨hi,hs⟩ := hr.2.2.2.2.2.2.2.1 h hh
    have hR : Closed (R (sourceToOrder r h)) p := by
      change Closed (permute _ (q (visitAt r (sourceToOrder r h)).source)) p
      rw [hs]
      exact (Strong.Restrict.closed_permute _ _ _).mpr hp
    rw [hroot.1 _ (by simpa [I] using hi)]
    exact (Strong.ClosedContact.closed_map Z (normalize_combination _ _) _ _).mpr ⟨p,hR,rfl⟩
  intro p hpf hpg
  exact hsep (Z p) (hface f hf p hpf) (hface g hg p hpg)

/-- In the accepted-mask setting, either directed certificate from U(b)
gives the strong pair conclusion in the physical mesh, for any glue mask. -/
theorem certified_mesh_pair (m : Mesh) (mask : List Bool) (hm : MeshValid m)
    (hr : RouteValid m mask (traversal m mask))
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ ds dr : Rat)
    (hD : FwdB2.TData2 m mask X Lay V (AdmW 4) C Γ) (hC : C<ds) (hΓ : Γ<dr)
    (f g : Nat) (hf : f<m.faces.length) (hg : g<m.faces.length)
    (q : Nat → Triangle Rat) (hglue : MaskGlued m mask q)
    (hdev : ∀ i, i<m.faces.length → Develops (q i) (faceAt m i).triangle)
    (hdis : PairwiseDisjoint m.faces.length q)
    (hcert :
      let r := traversal m mask
      let i := sourceToOrder r f
      let j := sourceToOrder r g
      FwdB.CertAny Lay V (AdmW 4) i j ds dr ∨ FwdB.CertAny Lay V (AdmW 4) j i ds dr)
    (marked : Fin 3 → Bool) : Strong.ClosedContact.ContactGlued (q f) (q g) marked := by
  obtain ⟨X0,hu,hrows⟩ := record_rows_closed m mask X Lay V C Γ ds dr hD hC hΓ
  let r := traversal m mask
  have hfi : sourceToOrder r f < CT.trF m mask := by
    simpa [r,CT.trF,CT.trIn] using (hr.2.2.2.2.2.2.2.1 f hf).1
  have hgi : sourceToOrder r g < CT.trF m mask := by
    simpa [r,CT.trF,CT.trIn] using (hr.2.2.2.2.2.2.2.1 g hg).1
  have hsep := record_pair_in_mesh _ mask hm hr f g hf hg
    q hglue hdev hdis X0 hu (hrows _ _ hfi hgi hcert)
  intro p hpf hpg
  exact False.elim (hsep p hpf hpg)

/-- Specialization to the unmodified label, reference, and mesh construction. -/
theorem reference_pair_in_mesh (x mask : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x = some src)
    (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (X Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (C Γ ds dr : Rat)
    (hD : Fib.TDataRef x mask X Lay V C Γ) (hC : C<ds) (hΓ : Γ<dr)
    (f g : Nat) (hf : f<(Labels.mesh x).faces.length) (hg : g<(Labels.mesh x).faces.length)
    (q : Nat → Triangle Rat) (hglue : MaskGlued (Labels.mesh x) mask q)
    (hdev : ∀ i, i<(Labels.mesh x).faces.length → Develops (q i) (faceAt (Labels.mesh x) i).triangle)
    (hdis : PairwiseDisjoint (Labels.mesh x).faces.length q)
    (hcert :
      let r := traversal (Labels.mesh x) mask
      let i := sourceToOrder r f
      let j := sourceToOrder r g
      FwdB.CertAny Lay V (AdmW 4) i j ds dr ∨ FwdB.CertAny Lay V (AdmW 4) j i ds dr)
    (marked : Fin 3 → Bool) : Strong.ClosedContact.ContactGlued (q f) (q g) marked :=
  certified_mesh_pair _ mask (Labels.mesh_valid x src hx) hr X Lay V C Γ ds dr hD.to_data
    hC hΓ f g hf hg q hglue hdev hdis hcert marked

end ConvexUnfolding.SectionJ.StrictRows

#print axioms ConvexUnfolding.SectionJ.StrictRows.reference_pair_in_mesh
