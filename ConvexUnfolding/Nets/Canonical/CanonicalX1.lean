module

public import ConvexUnfolding.Nets.Canonical.RobustX1
public import ConvexUnfolding.Nets.Canonical.NominalError
public import ConvexUnfolding.Nets.Canonical.Flat
public import ConvexUnfolding.Nets.Canonical.X1PropC
public import ConvexUnfolding.Nets.Tables.NominalHinge

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Canonical X1 for the actual final reference heights

The checked nominal row margins are transported through the literal
selected-height propagation. All finite geometry, field recurrence,
contact sign, layout and hinge obligations are discharged here.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.PropW
open ConvexUnfolding.SectionJ.Registered
open ConvexUnfolding.SectionI.Interface (W srcN srcT)
open Perturb

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem selected_row_margin (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o)
    (c : ContactCode) (hc : c∈CanB.candFlat) (a : RowCode) (ha : a∈c.2.2.2) :
    (det2 (contactRow c a).2.2 (sub2
      (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 c.1 (contactRow c a).2.1)
      (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 c.2.1 (contactRow c a).1))-
      slotRowValue (contactCoefficients nominalSlots c a) (boxParameter (srcN x) (srcT x))).abs<
        rowMargin (srcT x) := by
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  exact row_margin_of_vertex_error (srcN x) (srcT x) hT
    (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0)
    (selected_value_error H x src hx o ho geometry_checked) c hc a ha

theorem selected_contacts (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o) (c : ContactCode) (hc : c∈CanB.candFlat) :
    acceptFirstOrder (CanB.expectC (CanB.triL c.2.1) (CanB.triL c.1) c.2.2.1 c.2.2.2)
      (fun r => det2 r.2.2 (sub2
        (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 c.1 r.2.1)
        (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0 c.2.1 r.1)))=true := by
  have hT : 1≤srcT x := by
    rw [Interface.srcT_of_parse hx]
    exact ReliefSelection.sourceT_pos src hx
  exact contacts_of_vertex_error (srcN x) (srcT x) hT
    (CanB.valueOf CanB.footP (selectedHeight x o) nuC circumC 1 CanB.e0)
    (selected_value_error H x src hx o ho geometry_checked) c hc

theorem canonical_x1_at_reference (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (ho : Con.reference H x=some o) : Ext.x1 H x CanB.e0=true :=
  CanB.x1_e0_of_rows H x src hx o ho flat_e0
    (fun q hq => canonical_field_defined CanB.footP (selectedHeight x o) nuC circumC 1 q hq)
    (canonical_nominal_hinge (selectedHeight x o) nuC circumC)
    (selected_contacts H x src hx o ho)

/-- The canonical geometric X1 premise, with no remaining finite-certificate assumptions. -/
theorem canonical_geometric_x1 (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) : Ext.x1 H x CanB.e0=true := by
  obtain ⟨o,ho,_⟩ := Con.reference_spec H x src hx
  exact canonical_x1_at_reference H x src hx o ho

end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.canonical_geometric_x1
