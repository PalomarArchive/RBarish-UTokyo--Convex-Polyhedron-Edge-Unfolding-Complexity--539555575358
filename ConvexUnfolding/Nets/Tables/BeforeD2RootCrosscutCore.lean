module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardCorners
public import ConvexUnfolding.Nets.Tables.BeforeD2RootPaths

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# A stop-free descendant component for each actual root, before D2

An owned source cannot lead to another root. A baseline spoke incident to
the root ends at a vertex with at most one cut neighbour by D4. D1 leaves
the own-guard helpers as the remaining route from the root to the stopping
set. Every such route first meets the unique stopping corner of the local
cut component. Removing the first edge toward this corner disconnects it.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchCuts
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.G4
open ConvexUnfolding.SectionI.Fib.MC ConvexUnfolding.SectionI.Fib.L43

/-- A connected cut, its single-edge separation law, and the pre-D2 forest
determine a parent with a stop-free descendant region. -/
theorem root_crosscut_components (N : Nat) (mask : List Bool) (o : List Nat)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) mask))
    (acyclic : ∀ a b, Kmask N mask a b → ¬Desc (Kmask N mask) a b b)
    (c : Nat) (hc : c=0 ∨ c=1 ∨ c=2)
    (localStop : ∀ r s, stopB r=true → stopB s=true →
      Reach (guardLocalCut N mask c) c r → Reach (guardLocalCut N mask c) c s → r=s)
    (stop : ∃ s, stopB s=true ∧ Reach (Kmask N mask) c s) :
    ∃ y, Kmask N mask c y ∧
      ((∀ w, Desc (Kmask N mask) c y w → stopB w=false) ∧
        (∃ s, stopB s=true ∧ Reach (Kmask N mask) c s) ∧ ¬Desc (Kmask N mask) c y y) ∧
      y∈candidates c := by
  let K := Kmask N mask
  obtain ⟨s, hs, p⟩ := stop
  obtain ⟨r, hr, localPath, globalPath⟩ :=
    first_guard_exit N mask o c hc h3 ho hd K (fun _ _ h => h) s hs p
  have hrc : r ≠ c := by
    have hh := hr
    unfold stopB at hh; simp only [Bool.and_eq_true, decide_eq_true_eq] at hh; omega
  obtain ⟨y, hy, suffix⟩ := root_departure K c r globalPath hrc
  have hacyc := acyclic c y hy
  have havoids : Reach (avoid K c y) y r :=
    reach_mono (fun u v h => ⟨h.1, by
      rintro (⟨hu,_⟩ | ⟨_,hv⟩)
      · exact h.2.1 hu
      · exact h.2.2 hv⟩) suffix
  have sym : ∀ u v, avoid K c y u v → avoid K c y v u := by
    intro u v h
    refine ⟨Kmask_symm _ _ _ _ h.1, ?_⟩
    rintro (⟨hv,hu⟩ | ⟨hv,hu⟩)
    · exact h.2 (Or.inr ⟨hu,hv⟩)
    · exact h.2 (Or.inl ⟨hu,hv⟩)
  have hno : ¬ Desc K c y r := fun h => hacyc (reach_trans h (reach_symm sym havoids))
  have free : ∀ w, Desc K c y w → stopB w = false := by
    intro w hw
    cases hstop : stopB w with
    | false => rfl
    | true =>
      obtain ⟨z, hz, hzlocal, hzavoid⟩ :=
        first_guard_exit N mask o c hc h3 ho hd (avoid K c y) (fun _ _ h => h.1) w hstop hw
      have hzr := localStop z r hz hr hzlocal localPath
      subst z
      exact (hno hzavoid).elim
  have reaches : ∃ w, stopB w = true ∧ Reach K c w := ⟨r,hr,globalPath⟩
  exact ⟨y, hy, ⟨free, reaches, hacyc⟩,
    (beforeD2_root_descendants N mask o c y hc h3 ho hd hy free reaches).1⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.root_crosscut_components
