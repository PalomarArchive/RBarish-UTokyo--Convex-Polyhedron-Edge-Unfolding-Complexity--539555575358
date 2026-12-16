module

public import ConvexUnfolding.Nets.Canonical.WFootprintBinding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Uniform port gap for the extra terminal face of assembly B

In the 49-face layout, the baseline is the edge from corner 0 to corner 2
of root face 24. Every corner lies more than one quarter of a physical unit
below the baseline, except the two root endpoints and their copies in
faces 0 and 25. Both endpoint copies use a single retained tree step.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionI.PropW.Rows ConvexUnfolding.SectionI.PropW.FlatSep
open ConvexUnfolding.SectionI.PropW.FlatBind ConvexUnfolding.SectionI.PropW.BindData

noncomputable section

def wPortBase (f k : Nat) : Prop :=
  ((f=0 ∧ k=0) ∨ (f=24 ∧ k=0)) ∨ ((f=25 ∧ k=0) ∨ (f=24 ∧ k=2))

instance (f k : Nat) : Decidable (wPortBase f k) := by unfold wPortBase; infer_instance

def wPortClear (f k : Nat) : Bool :=
  decide ((flatQ (pt (cid fcB f k))).2 < -(1/4:Rat) ∨ wPortBase f k)

theorem w_port_clear_check : (List.range 49).all (fun f => (List.range 3).all (wPortClear f))=true := by
  decide +kernel

theorem w_port_corners : flatQ (pt (cid fcB 0 0))=(0,0) ∧ flatQ (pt (cid fcB 24 0))=(0,0) ∧
    flatQ (pt (cid fcB 25 0))=(1,0) ∧ flatQ (pt (cid fcB 24 2))=(1,0) := by decide +kernel

theorem w_terminal_gap (f k : Nat) (hf : f<49) (hk : k<3) :
    (flatQ (pt (cid fcB f k))).2 < -(1/4:Rat) ∨ wPortBase f k :=
  of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp w_port_clear_check f (List.mem_range.mpr hf)) k (List.mem_range.mpr hk))

theorem w_left_port_step : ∃ s∈stepsB, sG s=0 ∧ sF s=24 ∧ sKa s=0 ∧ sFa s=0 := by
  have h : stepsB.any (fun s => decide (sG s=0 ∧ sF s=24 ∧ sKa s=0 ∧ sFa s=0))=true := by decide +kernel
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  exact ⟨s,hs,of_decide_eq_true h⟩

theorem w_right_port_step : ∃ s∈stepsB, sG s=25 ∧ sF s=24 ∧ sKa s=0 ∧ sFa s=2 := by
  have h : stepsB.any (fun s => decide (sG s=25 ∧ sF s=24 ∧ sKa s=0 ∧ sFa s=2))=true := by decide +kernel
  obtain ⟨s,hs,h⟩ := List.any_eq_true.mp h
  exact ⟨s,hs,of_decide_eq_true h⟩

/-- The four exceptional corner records in any glued development are exactly its two port endpoints. -/
theorem w_terminal_port_glue (Q : Nat → Nat → Point Rat)
    (hQ : ∀ s∈stepsB, sG s≠sF s → Q (sG s) (sKa s)=Q (sF s) (sFa s)) :
    Q 0 0=Q 24 0 ∧ Q 25 0=Q 24 2 := by
  obtain ⟨s,hs,hg,hf,ha,hb⟩ := w_left_port_step
  obtain ⟨t,ht,htg,htf,hta,htb⟩ := w_right_port_step
  constructor
  · simpa only [hg,hf,ha,hb] using hQ s hs (by omega)
  · simpa only [htg,htf,hta,htb] using hQ t ht (by omega)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_terminal_gap
#print axioms ConvexUnfolding.SectionJ.Canonical.w_terminal_port_glue
