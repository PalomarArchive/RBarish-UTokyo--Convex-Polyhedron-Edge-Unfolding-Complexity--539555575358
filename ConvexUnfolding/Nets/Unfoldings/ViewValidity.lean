module

public import ConvexUnfolding.Nets.Unfoldings.UnionForest
public import ConvexUnfolding.Nets.Labels.Layout
public import ConvexUnfolding.Nets.Strong.AsmMatch

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every successful assembly view has a valid tree route

The forest component count is supplied by UnionForest, so validity no longer
requires a separate per-part counting certificate or a canonical exterior.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development

open ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (viewMeshA)
open ConvexUnfolding.SectionI.PropW.TreeCert
open ConvexUnfolding.SectionI.PropW.BodyView
open ConvexUnfolding.SectionI.PropW.ViewValid
open ConvexUnfolding.SectionI.PropW.LocalComb (srcN_pos)

set_option maxRecDepth 2000

theorem body_part_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (e : W) (parts : List (List Nat))
    (hu : ufTreeParts (nFaces (srcN x)) (fixedL (srcN x)) (retainedPairs (srcN x) e)=some parts)
    (part : List Nat) (hp : part∈parts) :
    MeshValid (viewMesh (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e) part).1 ∧
      RouteValid (viewMesh (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e) part).1
        (viewMesh (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e) part).2
        (traversal (viewMesh (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e) part).1
          (viewMesh (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e) part).2) := by
  have hmd := Labels.mesh_from_data x src hx
  have hN := srcN_pos x src hx
  obtain ⟨hlen,hinj,_,_⟩ := body_faces Ext.coeffHeight x src hx (Labels.mesh x) hmd
  have hps : ∀ q, q∈retainedPairs (srcN x) e →
      q.1∈fixedL (srcN x) ∧ q.2∈fixedL (srcN x) := by
    intro q hq
    have hh := (List.mem_filter.mp hq).2
    simpa only [Bool.and_eq_true,List.contains_iff_mem] using hh
  have hVl : ∀ v, v∈fixedL (srcN x) → v<nFaces (srcN x) :=
    fun v hv => List.mem_range.mp (List.mem_filter.mp hv).1
  obtain ⟨rep,hrun,_,hgr⟩ := uf_some_J (nFaces (srcN x)) (fixedL (srcN x))
    (retainedPairs (srcN x) e) (fun q hq => ⟨hVl _ (hps q hq).1,hVl _ (hps q hq).2⟩) parts hu
  have hpart : part∈ufGroups (fixedL (srcN x)) rep := by rw [← hgr]; exact hp
  exact wvalid_of_bridge (Labels.mesh x) (srcN x) (retainedPairs (srcN x) e)
    (fixedL (srcN x)) rep part (Labels.mesh_valid x src hx)
    (fun f hf => by rw [hlen]; exact actIdx_lt _ f hf) hinj (facePair_nodup _ _ hmd)
    (fun q hq => by
      obtain ⟨h1,h2,ell,hell,hiff⟩ := retained_label _ hN e q hq
      exact body_edge_of_label Ext.coeffHeight x src hx _ hmd q ell hell h1 h2 hiff)
    hVl (fixedL_nodup _) hps hrun hpart
    (UnionForest.part_count _ _ _ rep (fixedL_nodup _) hVl hps hrun part hpart)

theorem assembly_view_valid (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (e : W) (l : List (List Nat × List (Nat × Nat)))
    (hl : asmData (srcN x) e=some l) (d : List Nat × List (Nat × Nat)) (hd : d∈l) :
    MeshValid (viewMeshA (Labels.mesh x) d.1 d.2).1 ∧
      RouteValid (viewMeshA (Labels.mesh x) d.1 d.2).1 (viewMeshA (Labels.mesh x) d.1 d.2).2
        (traversal (viewMeshA (Labels.mesh x) d.1 d.2).1 (viewMeshA (Labels.mesh x) d.1 d.2).2) := by
  unfold asmData at hl
  dsimp only at hl
  cases hu : ufTreeParts (nFaces (srcN x)) (fixedL (srcN x)) (retainedPairs (srcN x) e) with
  | none => rw [hu] at hl; cases hl
  | some parts =>
    rw [hu] at hl
    dsimp only at hl
    split at hl
    · cases hl
      obtain ⟨part,hp,rfl⟩ := List.mem_map.mp hd
      have hv := body_part_valid x src hx e parts hu part hp
      simp only [Ext.viewMesh_eq] at hv
      simpa only using hv
    · cases hl

end ConvexUnfolding.SectionJ.Development

#print axioms ConvexUnfolding.SectionJ.Development.body_part_valid
#print axioms ConvexUnfolding.SectionJ.Development.assembly_view_valid
