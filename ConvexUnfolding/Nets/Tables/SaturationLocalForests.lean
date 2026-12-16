module
public import ConvexUnfolding.Nets.Tables.SaturationProjection
public import ConvexUnfolding.Nets.Tables.SaturationCounts
public import ConvexUnfolding.Nets.TheoremT.ExteriorLowerAssembly

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Every induced exterior face set of a retained full tree is a forest
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode (Adj)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionJ.Development.UnionForest (run_count)

theorem pred_filterMap_eq (ids : List Nat) (w : List Bool) (ends : Nat → Nat × Nat) :
    ids.filterMap (fun i => if bit w i then some (ends i) else none) =
      (ids.filter (bit w)).map ends := by
  induction ids with
  | nil => rfl
  | cons i ids ih => cases h : bit w i <;> simp [h,ih]

theorem local_ends_inside (ff : List Nat) (e : List Bool) (p : Nat × Nat)
    (hp : p∈pySel e ff) : p.1∈ff ∧ p.2∈ff := by
  obtain ⟨i,hi,h⟩ := List.mem_filterMap.mp hp
  split at h
  · next hb =>
    simp only [Option.some.injEq] at h
    subst p
    simp only [Bool.and_eq_true,List.contains_iff_mem] at hb
    exact ⟨hb.1.2,hb.2⟩
  · exact absurd h (by simp)

theorem local_union_of_fullTree (N : Nat) (hN : 1≤N) (s e : List Bool)
    (hs : s.length=3*N) (he : e.length=2697)
    (ht : FullTree N 1797 2697 (extEnds N) e s) (ff : List Nat) (hf : ∀ q ∈ ff, q<1797) :
    ∃ r, ufRun (List.range 1797) (pySel e ff)=some r := by
  obtain ⟨r,hr⟩ := full_union_of_retained N hN s e hs he ht
  obtain ⟨b,hb,hRun⟩ := success_suffix _ _ _ _ hr
  rw [List.length_range] at hb
  let F (q : Nat) := q+(2*N+1)
  let big (i : Nat) := if bit e i then some (extEnds N i) else none
  let small (i : Nat) := if bit e i && !isPortB (E0 i) && ff.contains (I0 i).1 && ff.contains (I0 i).2 then some (I0 i) else none
  change ∃ r, ufRun (List.range 1797) ((List.range 2697).filterMap small)=some r
  apply project_run 1797 (2*N+1+1797) F (by intro u hu; dsimp [F]; omega) small big _ _ b r
      List.length_range hb
  · intro u v hu hv h
    rw [ufFind_range 1797 u hu,ufFind_range 1797 v hv] at h
    rw [h]
  · intro i hi p h
    have hi' := List.mem_range.mp hi
    unfold small at h
    split at h
    · next hcond =>
      simp only [Option.some.injEq] at h
      subst p
      simp only [Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem] at hcond
      obtain ⟨⟨⟨hbit,hnp⟩,hu⟩,hv⟩ := hcond
      refine ⟨?_,hf _ hu,hf _ hv⟩
      simp only [big,hbit,ite_true,extEnds_nonport N i hi' hnp,F]
    · simp at h
  · unfold big
    rw [pred_filterMap_eq]
    simpa only [selectedPairs,he] using hRun

theorem local_tree_count (ff : List Nat) (e : List Bool) (r : List Nat)
    (hf : ∀ q ∈ ff, q<1797) (hnd : ff.Nodup)
    (hr : ufRun (List.range 1797) (pySel e ff)=some r) (k : Nat)
    (hk : (pySel e ff).length + k = ff.length) :
    (ufTreeParts 1797 ff (pySel e ff)).map List.length=some k := by
  have h := run_count 1797 ff _ r hnd hf (local_ends_inside ff e) hr
  simp only [ufTreeParts,hr,Option.map_some,ufGroups,List.length_map,Option.some.injEq]
  omega

#print axioms local_union_of_fullTree
end ConvexUnfolding.SectionK.Saturation
