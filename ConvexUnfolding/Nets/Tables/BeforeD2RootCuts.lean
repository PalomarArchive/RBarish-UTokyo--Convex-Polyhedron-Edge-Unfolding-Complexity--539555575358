module

public import ConvexUnfolding.Nets.Tables.BeforeD2RootFootprint
public import ConvexUnfolding.Nets.Fibers.ScoreOwn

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

/-- The finite descendant list used in the score has exactly the owned source
vertices, using the literal mask and its source word. -/
theorem beforeD2_root_source_list (N : Nat) (m : List Bool) (o : List Nat) (c y : Nat)
    (hc : c = 0 ∨ c = 1 ∨ c = 2)
    (h3 : ThreeRootCut N (srcPart (3*N) (srcPos N) m))
    (ho : IsOwnerWord N (srcPart (3*N) (srcPos N) m) o)
    (hd : DecodeBeforeD2 N (extPart 2697 (extPos N) m))
    (hpar : Kmask N m c y) (hfree : ∀ w, Desc (Kmask N m) c y w → stopB w = false)
    (hreach : ∃ r, stopB r = true ∧ Reach (Kmask N m) c r) :
    let S := RM.descList (Kmask N m) c y (285 + N)
    S.Nodup ∧ (∀ w, w ∈ S ↔ Desc (Kmask N m) c y w) ∧
      ∀ i, i < N → (285 + i ∈ S ↔ o.getD i 0 = c) := by
  obtain ⟨hy, hclass⟩ := beforeD2_root_descendants N m o c y hc h3 ho hd hpar hfree hreach
  obtain ⟨hy3, hy285⟩ := SOwn.cand_range c hc y hy
  have hb : baseOf c < 285 := by
    obtain ⟨hb0, hb1, hb2⟩ := base_vals
    rcases hc with rfl | rfl | rfl <;> omega
  have hB : ∀ w, Desc (Kmask N m) c y w → w < 285 + N := by
    intro w hw
    rcases hclass w hw with h | h | h | h
    · omega
    · exact h.1.2
    · omega
    · have := RG4.helper_lt c hc w h
      omega
  have hm := RM.mem_descList (Kmask N m) c y (285 + N) hB
  refine ⟨RM.descList_nodup _ _ _ _, hm, ?_⟩
  intro i hi
  rw [hm]
  constructor
  · intro h
    rcases hclass (285 + i) h with hr | hs | hbase | hh
    · omega
    · have hval := hs.2
      unfold ownM at hval
      rwa [if_neg (by omega), show 285 + i - 285 = i by omega] at hval
    · omega
    · have := RG4.helper_lt c hc (285 + i) hh
      omega
  · exact SOwn.own_desc N m o ho c y hy3 hy285 i hi

end ConvexUnfolding.SectionJ.Registered

namespace ConvexUnfolding.SectionK.RootCutGeometry

open ConvexUnfolding.SectionI.Fib ConvexUnfolding.ConnectedDevelopment

/-- A retained own-baseline spoke places the baseline center beyond the
stop-free root descendant sector. -/
theorem retained_baseline_not_desc (N : Nat) (m : List Bool) (c y : Nat)
    (hc : c=0 ∨ c=1 ∨ c=2) (hfree : ∀ w, L43.Desc (MC.Kmask N m) c y w → L43.stopB w=false)
    (hn : ¬MC.Kmask N m c (L43.baseOf c)) : ¬ L43.Desc (MC.Kmask N m) c y (L43.baseOf c) := by
  have hb : c≠L43.baseOf c := by
    obtain ⟨b0,b1,b2⟩ := L43.base_vals
    rcases hc with rfl|rfl|rfl <;> omega
  have none (v : Nat) (p : L43.Desc (MC.Kmask N m) c y v) : v≠L43.baseOf c := by
    induction p with
    | refl => exact hb
    | @step a b pr edge _ =>
      intro eqn
      subst b
      have he := MC.Kmask_symm N m _ _ edge.1
      rcases L43R.dataC_spec c hc a (BC.hKC_of N m c hc a he) with ha | stop
      · exact hn (ha ▸ edge.1)
      · exact (Bool.false_ne_true ((hfree a pr).symm.trans stop))
  exact fun p => (none _ p) rfl

#print axioms retained_baseline_not_desc
end ConvexUnfolding.SectionK.RootCutGeometry

#print axioms ConvexUnfolding.SectionJ.Registered.beforeD2_root_descendants

#print axioms ConvexUnfolding.SectionJ.Registered.beforeD2_root_source_list
