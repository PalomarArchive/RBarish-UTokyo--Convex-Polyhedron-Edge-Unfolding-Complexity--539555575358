module

public import ConvexUnfolding.Nets.Tables.DecodeBeforeD2
public import ConvexUnfolding.Nets.Fibers.HUniq

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Cut neighbours and root descendants before the active-baseline test

The baseline disk has three faces. D4 retains two interior edges, leaving
at most one cut spoke at its center. The proof uses the inherited incidence
counts for the three literal baseline rows. D1 then supplies the required
root edges in the revised footprint lemma. The source-cut, owner, parent
and stop-set premises are explicit, including the stopping vertex 9.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.L43 ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.HU

/-- D4 forces uniqueness of the cut spoke at the literal baseline vertex. -/
theorem beforeD2_spoke_unique (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) m)) :
    ∀ v v', Kmask N m (baseOf c) v → Kmask N m (baseOf c) v' → v' = v := by
  intro v v' hv hv'
  apply Classical.byContradiction
  intro hne
  obtain ⟨hbm, hbv⟩ := rows_of c hc
  generalize hbdef : baselineRows.getD c (0,0) = b at hbm hbv
  have hbase : baseOf c = b.2 := by unfold baseOf; rw [hbdef]
  rw [hbase] at hv hv'
  have hC : 3 ≤ b.2 ∧ b.2 < 285 := by rcases hbv with rfl | rfl | rfl <;> decide
  have hsel : selOK b = true := by
    rcases hbv with rfl | rfl | rfl
    · exact selOK_all.1
    · exact selOK_all.2.1
    · exact selOK_all.2.2
  have hcnt : cntOK b = true := by
    rcases hbv with rfl | rfl | rfl
    · exact cntOK_all.1
    · exact cntOK_all.2.1
    · exact cntOK_all.2.2
  unfold cntOK at hcnt
  simp only [Bool.and_eq_true, beq_iff_eq] at hcnt
  obtain ⟨hcf, hct⟩ := hcnt
  have hD4 := beforeD2_baseline hd b hbm
  have h2 := tp_one _ _ hD4 (by
    rw [show (List.range 1797).countP (inBaseline b) = (List.range 1797).countP (inBL b) from
      List.countP_congr (fun q _ => by rw [inBaseline_eq])]
    exact hcf)
  -- the two cut spokes
  obtain ⟨x1, hx1, ht1, hb1, hs1⟩ := cut_spoke N m b.2 v hC.1 hC.2 hv
  obtain ⟨x2, hx2, ht2, hb2, hs2⟩ := cut_spoke N m b.2 v' hC.1 hC.2 hv'
  have hx12 : x1 ≠ x2 := by
    intro h; subst h
    rw [hs1] at hs2
    have e1 := congrArg Prod.fst hs2
    have e2 := congrArg Prod.snd hs2
    simp only [] at e1 e2
    apply hne
    rcases Nat.le_total b.2 v with h1 | h1 <;> rcases Nat.le_total b.2 v' with h2 | h2
    · rw [Nat.max_eq_right h1, Nat.max_eq_right h2] at e2; omega
    · rw [Nat.min_eq_left h1, Nat.min_eq_right h2] at e1
      rw [Nat.max_eq_right h1, Nat.max_eq_left h2] at e2; omega
    · rw [Nat.min_eq_right h1, Nat.min_eq_left h2] at e1
      rw [Nat.max_eq_left h1, Nat.max_eq_right h2] at e2; omega
    · rw [Nat.min_eq_right h1, Nat.min_eq_right h2] at e1; omega
  let s := (List.range 2697).filter (touchesB b.2)
  have hmemS : ∀ x, x < 2697 → touchesB b.2 x = true → x ∈ s := fun x hx ht =>
    List.mem_filter.mpr ⟨List.mem_range.mpr hx, ht⟩
  obtain ⟨t, ht⟩ := third s hct (List.nodup_range.filter _) x1 x2 (hmemS x1 hx1 ht1) (hmemS x2 hx2 ht2) hx12
  have hle : (selEdges N (extPart 2697 (extPos N) m) (inBaseline b)).length ≤ 1 := by
    unfold selEdges
    apply len_le_one _ _ t
    intro x hx hs
    split at hs
    · next hcond =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      obtain ⟨⟨⟨hbit, hpi⟩, hf1⟩, hf2⟩ := hcond
      have hnp := nonport_of_ne N x hx (isPortIdx_false N hpi)
      rw [locEnds_nonport N x hx hnp, inBaseline_eq] at hf1 hf2
      have hall := List.all_eq_true.mp hsel x (List.mem_range.mpr hx)
      rw [lkE, lkI] at hall
      simp only [hnp, hf1, hf2, Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_or] at hall
      apply ht x (hmemS x hx hall)
      · intro h; subst h; rw [hb1] at hbit; exact Bool.false_ne_true hbit
      · intro h; subst h; rw [hb2] at hbit; exact Bool.false_ne_true hbit
    · simp at hs
  omega

/-- The root parent and all cut descendants lie in the checked footprint. -/
theorem beforeD2_root_descendants (N : Nat) (m : List Bool) (o : List Nat) (c y : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) m)) (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) m))
    (hpar : Kmask N m c y) (hfree : ∀ w, Desc (Kmask N m) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N m) c r) :
    y ∈ candidates c ∧
    ∀ w, Desc (Kmask N m) c y w →
      w = c ∨ (Src N w ∧ ownM o w = c) ∨ w = baseOf c ∨ isHelper (guardOf c) w = true := by
  have hc3 : c < 3 := by omega
  refine L43R.lemma43_mesh_rev (Kmask N m) (Kmask_symm N m) c y hc (Src N) (ownM o) (SrcEdge N)
    (MD.hKX_of N m c hc) (MD.hKH_of N m c hc) (MD.hreq_of N m c hc3 (beforeD2_required hd))
    (hXsrc_of N m o h3 ho c hc3) (hS_of N m o h3 ho c) (BC.hKC_of N m c hc)
    (beforeD2_spoke_unique N m c hc hd) ?_ hpar hfree hreach
  intro v hv
  unfold Src at hv
  unfold stopB
  have : ¬ (v ≤ 9) := by omega
  simp [this]

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.beforeD2_root_descendants
