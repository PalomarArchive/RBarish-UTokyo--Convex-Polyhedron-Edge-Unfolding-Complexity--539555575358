module
public import ConvexUnfolding.Nets.Tables.SaturationPieces
public import ConvexUnfolding.Nets.Unfoldings.AssemblyGraph

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The retained-edge partition for every exterior word

The forest edge counts below are those of the decoder on its literal guard
and baseline face lists. Equality in the full tree budget forces D1 and
the exact number of retained edges in each piece.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData

def retainedCounts (e : List Bool) (parts : List (List Nat)) : List Nat :=
  parts.map (fun faces => (pySel e faces).length)

theorem retained_counts_windows (e : List Bool) (ws : List (Nat × Nat)) :
    retainedCounts e (ws.map windowFaces) =
      (ws.map windowIds).map (fun ids => ids.countP (bit e)) := by
  simp only [retainedCounts,List.map_map,Function.comp_def,retained_window]

theorem retained_partition (e : List Bool) (he : e.length=2697) :
    e.count true = requiredIds.countP (bit e) +
      (retainedCounts e pyGuardFaces).sum + (retainedCounts e pyBaselineFaces).sum := by
  rw [←guardWindows_faces,←baselineWindows_faces,retained_counts_windows,retained_counts_windows,
    guardIds_windows,baselineIds_windows]
  have hb := ConvexUnfolding.SectionJ.Development.AssemblyGraph.bit_range_count e
  rw [he,←List.countP_eq_length_filter] at hb
  have hcounts := List.Perm.countP_eq (bit e) pieces_perm
  rw [List.countP_flatten,allPieces,List.map_cons,List.map_append,List.sum_cons,List.sum_append,hb] at hcounts
  rw [Nat.add_assoc]
  exact hcounts.symm

theorem compulsory_of_count (N : Nat) (e : List Bool)
    (h : requiredIds.countP (bit e)=36) : required0.all (bitEdge N e)=true := by
  have hall := List.countP_eq_length.mp (h.trans requiredIds_length.symm)
  apply List.all_eq_true.mpr
  intro d hd
  have hm := List.all_eq_true.mp required_py.2.2 d hd
  have hm' : d ∈ pyRequired := by simpa using hm
  rw [ConvexUnfolding.SectionI.Ext.bitEdge_eq]
  apply hall
  rw [←requiredIds_labels]
  exact List.mem_map.mpr ⟨d,hm',rfl⟩

theorem decoder_piece_saturation (N : Nat) (e s : List Bool) (he : e.length=2697)
    (htree : e.count true + s.count true + 1 = 2*N+1+1797)
    (hsource : s.count true ≤ 2*N)
    (hg : ∀ ff ∈ pyGuardFaces, (pySel e ff).length ≤ 135)
    (hb : ∀ ff ∈ pyBaselineFaces, (pySel e ff).length ≤ 2) :
    required0.all (bitEdge N e)=true ∧ e.count true=1797 ∧ s.count true=2*N ∧
      (∀ ff ∈ pyGuardFaces, (pySel e ff).length=135) ∧
      (∀ ff ∈ pyBaselineFaces, (pySel e ff).length=2) := by
  have hsum := retained_partition e he
  have hreq : requiredIds.countP (bit e) ≤ 36 := by
    rw [←requiredIds_length]
    exact List.countP_le_length
  obtain ⟨hs,hr,hgs,hbs⟩ := edge_saturation N (s.count true) (requiredIds.countP (bit e))
    (retainedCounts e pyGuardFaces) (retainedCounts e pyBaselineFaces)
    (by simp only [retainedCounts,List.length_map]; rfl)
    (by simp only [retainedCounts,List.length_map]; rfl)
    hsource hreq (by simpa [retainedCounts] using hg) (by simpa [retainedCounts] using hb) (by omega)
  refine ⟨compulsory_of_count N e hr,by omega,hs,?_,?_⟩
  · intro ff hff
    exact hgs _ (List.mem_map.mpr ⟨ff,hff,rfl⟩)
  · intro ff hff
    exact hbs _ (List.mem_map.mpr ⟨ff,hff,rfl⟩)

#print axioms decoder_piece_saturation
end ConvexUnfolding.SectionK.Saturation
