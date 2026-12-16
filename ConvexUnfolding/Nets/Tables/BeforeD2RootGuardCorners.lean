module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardBudget
public import ConvexUnfolding.Nets.Tables.BeforeD2RootEdgeCount
public import ConvexUnfolding.Nets.Tables.RootHelperField

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Uniqueness of a stopping corner reached through a root guard

Global cut connectivity links every helper to some corner of its own guard.
Were two different stopping corners connected internally to the root, all
three corners would be in that component. Its 71 vertices would require
at least 70 internal cut labels, contradicting the D3 bound of 69.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

def stopsAndRoot (c : Nat) : List Nat :=
  [(guardOf c).corners.1, (guardOf c).corners.2.1, (guardOf c).corners.2.2]

private def guardVertices (c : Nat) : List Nat :=
  stopsAndRoot c ++ List.range' (guardOf c).vertexStart 68

private theorem guard_info (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) :
    c ∈ stopsAndRoot c ∧ (guardVertices c).Nodup ∧ (guardVertices c).length = 71 ∧
      10 ≤ (guardOf c).vertexStart := by
  rcases hc with rfl | rfl | rfl <;> decide +kernel

private theorem local_neighbor_in_guard (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (u v : Nat)
    (hu : isHelper (guardOf c) u = true) (h : UpEdge u v) : inG (guardOf c) v = true := by
  have hx : dataH c = true := dataH_c c hc
  unfold dataH at hx
  simp only [Bool.and_eq_true] at hx
  obtain ⟨hfaces, hcorners⟩ := hx
  obtain ⟨_, f, hf, huf, hvf⟩ := h
  have hfa := List.all_eq_true.mp hfaces f hf
  have hany : [f.1, f.2.1, f.2.2].any (isHelper (guardOf c)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨u, ?_, hu⟩
    unfold inFace at huf
    simp only [Bool.or_eq_true, beq_iff_eq] at huf
    rcases huf with (h | h) | h <;> simp [h]
  simp only [hany, Bool.not_true, Bool.false_or] at hfa
  have hv : v ∈ [f.1, f.2.1, f.2.2] := by
    unfold inFace at hvf
    simp only [Bool.or_eq_true, beq_iff_eq] at hvf
    rcases hvf with (h | h) | h <;> simp [h]
  exact List.all_eq_true.mp hfa v hv


private theorem local_support (N : Nat) (m : List Bool) (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (u v : Nat) (h : guardLocalCut N m c u v) :
    v ∈ stopsAndRoot c ∨ isHelper (guardOf c) v = true := by
  rcases h with ⟨hK, hu | hv⟩
  · have hg := local_neighbor_in_guard c hc u v hu (MD.hKH_of N m c hc u v hu hK)
    simpa only [inG, Bool.or_eq_true, beq_iff_eq, stopsAndRoot, List.mem_cons, List.not_mem_nil,
      or_false, or_assoc] using hg
  · exact Or.inr hv

theorem helper_reaches_guard_corner_of_connected (N : Nat) (mask : List Bool)
    (connected : ∀ v, v<901+N → Reach (Kmask N mask) 0 v)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (v : Nat) (hv : isHelper (guardOf c) v = true) :
    ∃ w ∈ stopsAndRoot c, Reach (guardLocalCut N mask c) v w := by
  have hvb := (root_guard_helper_range c hc v hv).2
  have path := reach_symm (Kmask_symm N mask)
    (connected v (by omega))
  have step : ∀ a b, Kmask N mask a b →
      guardLocalCut N mask c a b ∨ ¬ isHelper (guardOf c) a = true := by
    intro a b hab
    by_cases ha : isHelper (guardOf c) a = true
    · exact Or.inl ⟨hab, Or.inl ha⟩
    · exact Or.inr ha
  have hstart := (guard_info c hc).2.2.2
  have h0 : ¬ isHelper (guardOf c) 0 = true := by
    unfold isHelper; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have exit : ∃ w, (¬ isHelper (guardOf c) w = true) ∧ Reach (guardLocalCut N mask c) v w := by
    rcases reach_first_exit step path with h | h
    · exact ⟨0,h0,h⟩
    · exact h
  obtain ⟨w, hn, hw⟩ := exit
  refine ⟨w, ?_, hw⟩
  cases hw with
  | refl => exact (hn hv).elim
  | step p e => exact (local_support _ _ c hc _ _ e).resolve_right hn

theorem unique_guard_stop_of_connected (N : Nat) (mask : List Bool)
    (connected : ∀ v, v<901+N → Reach (Kmask N mask) 0 v)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) mask)) :
    ∀ r s, stopB r = true → stopB s = true →
      Reach (guardLocalCut N mask c) c r → Reach (guardLocalCut N mask c) c s →
      r = s := by
  intro r s hr hs hpr hps
  obtain ⟨hcMem, hnodup, hlen, hstart⟩ := guard_info c hc
  have sc : ∀ v, stopB v = true → Reach (guardLocalCut N mask c) c v →
      v ∈ stopsAndRoot c := by
    intro v hv path
    cases path with
    | refl => exact hcMem
    | step p step =>
      rcases local_support _ _ c hc _ _ step with h | h
      · exact h
      · unfold stopB at hv; unfold isHelper at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv h
        omega
  have hrc := sc r hr hpr
  have hsc := sc s hs hps
  apply Classical.byContradiction
  intro hne
  have exhausted : ∀ v ∈ stopsAndRoot c, v = c ∨ v = r ∨ v = s := by
    intro v hv
    have eq0 : stopsAndRoot 0 = [0,3,4] := rfl
    have eq1 : stopsAndRoot 1 = [1,5,4] := rfl
    have eq2 : stopsAndRoot 2 = [9,8,2] := rfl
    unfold stopB at hr hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr hs
    rcases hc with rfl | rfl | rfl <;>
      simp only [eq0, eq1, eq2, List.mem_cons, List.not_mem_nil, or_false] at hv hrc hsc <;> omega
  have cornerConn : ∀ v ∈ stopsAndRoot c, Reach (guardLocalCut N mask c) c v := by
    intro v hv
    rcases exhausted v hv with rfl | rfl | rfl
    · exact Reach.refl
    · exact hpr
    · exact hps
  have allConn : ∀ v ∈ guardVertices c, Reach (guardLocalCut N mask c) c v := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact cornerConn v h
    · have hh : isHelper (guardOf c) v = true := by
        simpa only [isHelper, Bool.and_eq_true, decide_eq_true_eq, List.mem_range'_1] using h
      obtain ⟨w, hw, path⟩ := helper_reaches_guard_corner_of_connected N mask connected c hc v hh
      exact reach_trans (cornerConn w hw) (reach_symm (guardLocalCut_symm _ _ c) path)
  have hsize := cut_component_size_le _ _ _ c hnodup (guardLocalCut_mem N c hc mask) allConn
  have hle := guardCutPairs_budget _ c hc _ hd
  omega

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.unique_guard_stop_of_connected
