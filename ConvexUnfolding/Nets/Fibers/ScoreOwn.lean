module

public import ConvexUnfolding.Nets.Fibers.RootMask

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Owned sources are descendants (`hown` of `SRoot.hqx_root01` / `hqx_root2`)

Proved, for every `N`, every mask `m` (sorted label order `ExteriorMesh.fullLabels N`) and every
owner word `o` of the source word `srcPart (3N) (srcPos N) m`:

* `padj_kmask`: a cut edge `PAdj` of the source-patch model is a cut label of the mask,
  with endpoints mapped by `SourcePatchLabels.act` (the converse of `MC.src_cut_padj`);
* `act_ne`: a vertex `y` with `3 ≤ y < 285` (a fixed non-root vertex, e.g. a helper) is not an
  `act`-image;
* `pr_desc`: a `PR` path from a root `c` to the primal source `3+i` gives `L43.Desc (Kmask N m) c y
  (285+i)` for every parent `y` with `3 ≤ y < 285` (the path never uses the edge `{c, y}`);
* `own_desc`: if `o[i] = c` then `285+i` is a descendant of `X_c` through its parent edge `c y`;
* `hown_of` / `hown_cand` / `hown_descList`: the hypothesis `hown` of `SRoot.hqx_root01`/`hqx_root2`
  for `sel = o.map (· == c)` and any list `S` with `w ∈ S ↔ Desc (Kmask N m) c y w`
  (`hown_cand`: `y ∈ G4.candidates c`; `hown_descList`: `S = RM.descList … (285+N)`).

Nothing about the geometry is assumed or proved here; `ThreeRootCut` is not needed.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Fib.SOwn

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.SourcePatchLabels ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

theorem act_mono (a b : Nat) (h : a < b) : act a < act b := by
  unfold act; split <;> split <;> omega

theorem primEnds_lt (i k : Nat) : (primEnds i k).1 < (primEnds i k).2 := by
  unfold primEnds; split
  · simp only []; omega
  · split <;> (simp only []; omega)

/-- `srcEdge j` is a label of the mesh, at position `srcPos N j`. -/
theorem srcPos_spec (N j : Nat) (hj : j < 3*N) :
    srcPos N j < (fullLabels N).length ∧ (fullLabels N).getD (srcPos N j) (0,0) = srcEdge j := by
  have hmem : srcEdge j ∈ fullLabels N := by
    refine (fullLabels_perm N).mem_iff.mpr (List.mem_append_right _ ?_)
    unfold srcEdges; exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hlt : srcPos N j < (fullLabels N).length := by
    unfold srcPos; exact List.idxOf_lt_length_of_mem hmem
  refine ⟨hlt, ?_⟩
  rw [getD_lt _ _ hlt]; unfold srcPos; exact List.getElem_idxOf hlt

/-- **A cut edge of the source-patch model is a cut label of the mask.** -/
theorem padj_kmask (N : Nat) (m : List Bool) (a b : Nat)
    (h : PAdj N (srcPart (3*N) (srcPos N) m) a b) : Kmask N m (act a) (act b) := by
  obtain ⟨i, k, hi, hk, hb, hj⟩ := h
  have hj3 : 3*i+k < 3*N := by omega
  obtain ⟨hlt, hget⟩ := srcPos_spec N (3*i+k) hj3
  have hdiv : (3*i+k)/3 = i := by omega
  have hmod : (3*i+k)%3 = k := by omega
  have hsrc : srcEdge (3*i+k) = (act (primEnds i k).1, act (primEnds i k).2) := by
    unfold srcEdge; rw [hdiv, hmod]
  have hmono := act_mono _ _ (primEnds_lt i k)
  refine ⟨srcPos N (3*i+k), hlt, ?_, ?_⟩
  · rw [hget, hsrc]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, Nat.min_eq_left (Nat.le_of_lt hmono), Nat.max_eq_right (Nat.le_of_lt hmono)]
    · rw [← h1, ← h2, Nat.min_eq_right (Nat.le_of_lt hmono), Nat.max_eq_left (Nat.le_of_lt hmono)]
  · unfold srcPart at hb
    rw [bit_ofFn _ _ hj3] at hb
    exact hb

/-- A fixed non-root vertex is not an `act`-image. -/
theorem act_ne (y : Nat) (hy3 : 3 ≤ y) (hy : y < 285) (a : Nat) : act a ≠ y := by
  unfold act; split <;> omega

/-- **`PR` paths give descendants.** -/
theorem pr_desc (N : Nat) (m : List Bool) (y : Nat) (hy3 : 3 ≤ y) (hy : y < 285) (a b : Nat)
    (h : PR N (srcPart (3*N) (srcPos N) m) a b) :
    Reach (avoid (Kmask N m) (act a) y) (act a) (act b) := by
  have himg := reach_image (T := avoid (Kmask N m) (act a) y) act (fun u v huv => Or.inl
    ⟨padj_kmask N m u v huv, fun hc => by
      rcases hc with ⟨_, hv⟩ | ⟨hu, _⟩
      · exact act_ne y hy3 hy v hv
      · exact act_ne y hy3 hy u hu⟩) h
  exact himg

/-- **An owned source is a descendant of its root.** -/
theorem own_desc (N : Nat) (m : List Bool) (o : List Nat)
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o) (c y : Nat) (hy3 : 3 ≤ y) (hy : y < 285)
    (i : Nat) (hi : i < N) (hoi : o.getD i 0 = c) : Desc (Kmask N m) c y (285 + i) := by
  obtain ⟨hc3, hpr⟩ := ho.2 i hi
  rw [hoi] at hc3 hpr
  have h := pr_desc N m y hy3 hy c (3+i) hpr
  rw [act_small c hc3, act_lt (3+i) (by omega), show 282 + (3+i) = 285 + i from by omega] at h
  exact h

/-- **`hown` for `sel = o.map (· == c)`.** -/
theorem hown_of (N : Nat) (m : List Bool) (o : List Nat)
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o) (c y : Nat) (hy3 : 3 ≤ y) (hy : y < 285)
    (S : List Nat) (hSd : ∀ w, w ∈ S ↔ Desc (Kmask N m) c y w) :
    ∀ i, i < N → (o.map (· == c)).getD i false = true → 285 + i ∈ S := by
  intro i hi hs
  have hlen : i < o.length := by rw [ho.1]; exact hi
  have hget : (o.map (· == c)).getD i false = (o.getD i 0 == c) := by
    simp [List.getD_eq_getElem?_getD, hlen]
  rw [hget, beq_iff_eq] at hs
  exact (hSd _).mpr (own_desc N m o ho c y hy3 hy i hi hs)

/-- A G4 candidate lies in `[3, 285)`. -/
theorem cand_range (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (y : Nat) (hy : y ∈ G4.candidates c) :
    3 ≤ y ∧ y < 285 := by
  have hh : G4.isHelper (G4.guardOf c) y = true := by
    unfold G4.candidates at hy; exact (List.mem_filter.mp hy).2
  refine ⟨?_, RG4.helper_lt c hc y hh⟩
  obtain ⟨s0, s1, s2⟩ := MD.starts
  unfold G4.isHelper at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hc with rfl | rfl | rfl
  · rw [s0] at hh; omega
  · rw [s1] at hh; omega
  · rw [s2] at hh; omega

/-- `hown` with the parent a G4 candidate (Lemma 4.3's conclusion). -/
theorem hown_cand (N : Nat) (m : List Bool) (o : List Nat)
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (y : Nat) (hy : y ∈ G4.candidates c)
    (S : List Nat) (hSd : ∀ w, w ∈ S ↔ Desc (Kmask N m) c y w) :
    ∀ i, i < N → (o.map (· == c)).getD i false = true → 285 + i ∈ S := by
  obtain ⟨h3, h285⟩ := cand_range c hc y hy
  exact hown_of N m o ho c y h3 h285 S hSd

/-- `hown` for `S = RM.descList (Kmask N m) c y n`, any bound `n` on the descendants. -/
theorem hown_descList (N : Nat) (m : List Bool) (o : List Nat)
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (y : Nat) (hy : y ∈ G4.candidates c) (n : Nat) (hB : ∀ w, Desc (Kmask N m) c y w → w < n) :
    ∀ i, i < N → (o.map (· == c)).getD i false = true → 285 + i ∈ RM.descList (Kmask N m) c y n :=
  hown_cand N m o ho c hc y hy _ (RM.mem_descList (Kmask N m) c y n hB)

end ConvexUnfolding.SectionI.Fib.SOwn
