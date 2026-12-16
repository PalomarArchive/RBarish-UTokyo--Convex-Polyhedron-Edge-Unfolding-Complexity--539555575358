module

public import ConvexUnfolding.Nets.Canonical.ContactAxes
public import ConvexUnfolding.Nets.Canonical.PerturbValues
public import ConvexUnfolding.Nets.Canonical.ReliefScale
public import ConvexUnfolding.Nets.Canonical.ContactRobust
public import ConvexUnfolding.Nets.Canonical.X1Rows

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The checked canonical contact margin absorbs the proved vertex budget

This is the quantitative assembly of the checked edge bounds, checked row
margins and literal determinant error. The actual vertex estimate is
supplied by NominalError in the final canonical X1 theorem.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open Perturb

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem row_margin_of_vertex_error (N T : Nat) (hT : 1≤T)
    (V : Nat → Nat → Q2)
    (hv : ∀ q, q<1797 → ∀ k : Fin 3,
      n1 (sub2 (V q k.val) (nominalSlotValue N T q k.val))≤valueError (heightError N T))
    (c : ContactCode) (hc : c∈CanB.candFlat) (a : RowCode) (ha : a∈c.2.2.2) :
    (det2 (contactRow c a).2.2 (sub2 (V c.1 (contactRow c a).2.1)
      (V c.2.1 (contactRow c a).1))-
      slotRowValue (contactCoefficients nominalSlots c a) (boxParameter N T)).abs<rowMargin T := by
  have hf := contact_face_bounds c hc
  have hk := contact_row_bounds c hc a ha
  have hvg := hv c.1 hf.1 ⟨a.2.1,hk.2.1⟩
  have hvf := hv c.2.1 hf.2 ⟨a.1,hk.1⟩
  have he := row_value_error (contactRow c a).2.2
    (V c.1 a.2.1) (nominalSlotValue N T c.1 a.2.1)
    (V c.2.1 a.1) (nominalSlotValue N T c.2.1 a.1)
    (valueError (heightError N T)) geometryBudget (contact_axis_bound c hc a ha) hvg hvf
  have hb := row_budget (heightError N T) (heightError_bounds N T hT).1
  have hs := heightError_margin N T hT
  have ht : slotRowValue (contactCoefficients nominalSlots c a) (boxParameter N T)=
      det2 (contactRow c a).2.2 (sub2
        (nominalSlotValue N T c.1 (contactRow c a).2.1)
        (nominalSlotValue N T c.2.1 (contactRow c a).1)) :=
    (row_from_vertex_slots nominalSlots (boxParameter N T) c.2.1 c.1 (contactRow c a)).symm
  rw [ht]
  have hle := Rat.le_trans he hb
  change (det2 (contactRow c a).2.2 (sub2 (V c.1 a.2.1) (V c.2.1 a.1))-
    det2 (contactRow c a).2.2 (sub2 (nominalSlotValue N T c.1 a.2.1)
      (nominalSlotValue N T c.2.1 a.1))).abs<rowMargin T
  grind

theorem contacts_of_vertex_error (N T : Nat) (hT : 1≤T)
    (V : Nat → Nat → Q2)
    (hv : ∀ q, q<1797 → ∀ k : Fin 3,
      n1 (sub2 (V q k.val) (nominalSlotValue N T q k.val))≤valueError (heightError N T))
    (c : ContactCode) (hc : c∈CanB.candFlat) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2 (V c.1 r.2.1) (V c.2.1 r.1)))=true :=
  contactMarginCheck_perturb nominalSlots c (canonical_contact_checked c hc)
    N T hT _ (row_margin_of_vertex_error N T hT V hv c hc)

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.contacts_of_vertex_error
