module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootLabels
public import ConvexUnfolding.Nets.Fibers.MaskCuts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# All literal vertex labels lie in one cut component once edge endpoints do
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib.MC

theorem literal_cut_connected (N : Nat) (mask : List Bool)
    (ends : ∀ e ∈ fullLabels N, Reach (Kmask N mask) e.1 e.2)
    (x0 : ∀ i, srcEdge (3*i+1)=(0,285+i)) :
    ∀ v, v < 901+N → Reach (Kmask N mask) 0 v := by
  have hfixed : ∀ t, t < 901 → Reach (Kmask N mask) 0 (sh N t) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases hz : t = 0
      · subst t
        rw [sh_small (by decide : 0 < 285)]
        exact Reach.refl
      obtain ⟨a, ha, edge⟩ := fixed_vertex_parent t (by omega) ht
      have pair : (sh N a, sh N t) ∈ fullLabels N := by
        apply (fullLabels_perm N).mem_iff.mpr
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(a,t), edge, rfl⟩)
      exact reach_trans (ih a ha (by omega))
        (ends (sh N a, sh N t) pair)
  intro v hv
  by_cases hlow : v < 285
  · have h := hfixed v (by omega)
    rwa [sh_small hlow] at h
  by_cases hsrc : v < 285 + N
  · let i := v-285
    have hi : i < N := by dsimp [i]; omega
    have hv' : v = 285 + i := by dsimp [i]; omega
    have hmem : (0,285+i) ∈ fullLabels N := by
      apply (fullLabels_perm N).mem_iff.mpr
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨3*i+1, List.mem_range.mpr (by omega), x0 i⟩
    rw [hv']
    exact ends _ hmem
  · have h := hfixed (v-N) (by omega)
    have hsh : sh N (v-N) = v := by
      unfold sh SectionC.FixedGuardConstruction.sourceShift
      rw [if_neg (by omega)]
      omega
    rwa [hsh] at h

#print axioms literal_cut_connected
end ConvexUnfolding.SectionJ.Registered
