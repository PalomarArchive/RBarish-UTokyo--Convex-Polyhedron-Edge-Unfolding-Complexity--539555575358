module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootGuardCounts
public import ConvexUnfolding.Nets.Tables.BeforeD2RootFootprint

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

/-- Any path to a stopping vertex has a prefix ending at a stopping corner
which is also reachable through the helper edges of the root guard. The
subrelation R allows the same argument after deleting an edge. -/
theorem first_guard_exit (N : Nat) (mask : List Bool) (o : List Nat)
    (c : Nat) (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) mask))
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) mask) o)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) mask)) (R : Nat → Nat → Prop)
    (hsub : ∀ u v, R u v → Kmask N mask u v) (r : Nat)
    (hr : stopB r = true) (path : Reach R c r) :
    ∃ z, stopB z = true ∧ Reach (guardLocalCut N mask c) c z ∧ Reach R c z := by
  let Hit := ∃ z, stopB z = true ∧ Reach (guardLocalCut N mask c) c z ∧ Reach R c z
  let Inside := fun v => v = c ∨ (Src N v ∧ ownM o v = c) ∨
    (v = baseOf c ∧ Kmask N mask c v) ∨
    (isHelper (guardOf c) v = true ∧ Reach (guardLocalCut N mask c) c v)
  have hh : ∀ v, Reach R c v → Inside v ∨ Hit := by
    intro v h
    induction h with
    | refl => exact Or.inl (Or.inl rfl)
    | @step u v p edge ih =>
      rcases ih with hin | hit
      · have hk := hsub u v edge
        rcases hin with hroot | ⟨hsrc,hown⟩ | ⟨hbase, hbcut⟩ | ⟨hhelp, hlocal⟩
        · subst u
          rcases MD.hKX_of N mask c hc v hk with hup | hse
          · rcases dataX_spec c hc v hup with hreq | hbl | hv
            · exact (MD.hreq_of N mask c (by omega) (beforeD2_required hd) v hreq hk).elim
            · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨hbl, hk⟩)))
            · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hv, reach_single ⟨hk, Or.inr hv⟩⟩)))
          · exact Or.inl (Or.inr (Or.inl (hXsrc_of N mask o h3 ho c (by omega) v hk hse)))
        · rcases hS_of N mask o h3 ho c u v hsrc hown hk with hus | hvc
          · exact Or.inl (Or.inr (Or.inl hus))
          · exact Or.inl (Or.inl hvc)
        · subst u
          have hvc := beforeD2_spoke_unique N mask c hc hd c v (Kmask_symm _ _ _ _ hbcut) hk
          exact Or.inl (Or.inl hvc)
        · have hL : Reach (guardLocalCut N mask c) c v :=
            Reach.step hlocal ⟨hk, Or.inl hhelp⟩
          rcases dataH_spec c hc u v hhelp (MD.hKH_of N mask c hc u v hhelp hk) with hv | hvc | hstop
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hv,hL⟩)))
          · exact Or.inl (Or.inl hvc)
          · exact Or.inr ⟨v,hstop,hL,Reach.step p edge⟩
      · exact Or.inr hit
  rcases hh r path with hin | hit
  · unfold stopB at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hin with h | ⟨hs,_⟩ | ⟨hb,_⟩ | ⟨hh,_⟩
    · omega
    · unfold Src at hs; omega
    · obtain ⟨b0,b1,b2⟩ := base_vals
      rcases hc with rfl | rfl | rfl <;> omega
    · obtain ⟨s0,s1,s2⟩ := MD.starts
      unfold isHelper at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      rcases hc with rfl | rfl | rfl <;> omega
  · exact hit

/-- Choose the final departure from c along a path from c to another vertex. -/
theorem root_departure (K : Nat → Nat → Prop) (c r : Nat) (p : Reach K c r) (hne : r ≠ c) :
    ∃ y, K c y ∧ Reach (fun u v => K u v ∧ u ≠ c ∧ v ≠ c) y r := by
  induction p with
  | refl => exact (hne rfl).elim
  | @step u v path he ih =>
    by_cases hu : u = c
    · subst u; exact ⟨v, he, Reach.refl⟩
    · obtain ⟨y, hy, hp⟩ := ih hu
      exact ⟨y, hy, Reach.step hp ⟨he, hu, hne⟩⟩

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.first_guard_exit
