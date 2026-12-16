module
public import ConvexUnfolding.Nets.Fibers.HUniq
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardCounts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The literal edge list covers every cut incident to a root-guard helper

A root guard has 204 labels touching its helpers. Every dual edge counted
by D3 lies among them; D3 uses 135 for retained adjacency of the 137 faces.
Thus at most 69 helper edges remain cut.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionH.CountingExterior
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

theorem root_guard_helper_range (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2) (v : Nat)
    (hh : isHelper (guardOf c) v = true) : 10 ≤ v ∧ v < 217 := by
  obtain ⟨s0,s1,s2⟩ := MD.starts
  unfold isHelper at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  rcases hc with rfl | rfl | rfl
  · rw [s0] at hh; omega
  · rw [s1] at hh; omega
  · rw [s2] at hh; omega

private theorem cutPair_at_helper (N c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (mask : List Bool) (u v : Nat) (hh : isHelper (guardOf c) u = true)
    (hk : Kmask N mask u v) :
    (min u v, max u v) ∈ guardCutPairs c (extPart 2697 (extPos N) mask) := by
  obtain ⟨hu10,hu217⟩ := root_guard_helper_range c hc u hh
  have hu3 : 3 ≤ u := by omega
  have hu285 : u < 285 := by omega
  have hv285 : v < 285 := by
    rcases dataH_spec c hc u v hh (MD.hKH_of N mask c hc u v hh hk) with h | h | h
    · have := (root_guard_helper_range c hc v h).2; omega
    · omega
    · unfold stopB at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  obtain ⟨k,hklen,_,hbit,he⟩ := HU.cut_spoke N mask u v hu3 hu285 hk
  have hf := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change sh N (E0 k).1 = min u v at hf
  change sh N (E0 k).2 = max u v at hs
  have heq : E0 k = (min u v,max u v) := Prod.ext
    ((sh_eq_small (by omega : min u v < 285)).mp hf)
    ((sh_eq_small (by omega : max u v < 285)).mp hs)
  have ht : rootGuardTouches c (E0 k) = true := by
    rw [heq]; unfold rootGuardTouches
    rcases Nat.le_total u v with h | h
    · simp [Nat.min_eq_left h, hh]
    · simp [Nat.max_eq_left h, hh]
  refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_range.mpr hklen, ?_⟩, heq⟩
  simp [ht, hbit]

theorem guardLocalCut_mem (N c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (mask : List Bool) (u v : Nat) (h : guardLocalCut N mask c u v) :
    (min u v, max u v) ∈ guardCutPairs c (extPart 2697 (extPos N) mask) := by
  rcases h with ⟨hk,hh|hh⟩
  · exact cutPair_at_helper N c hc mask u v hh hk
  · rw [Nat.min_comm u v, Nat.max_comm u v]
    exact cutPair_at_helper N c hc mask v u hh (Kmask_symm N mask u v hk)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.guardLocalCut_mem
