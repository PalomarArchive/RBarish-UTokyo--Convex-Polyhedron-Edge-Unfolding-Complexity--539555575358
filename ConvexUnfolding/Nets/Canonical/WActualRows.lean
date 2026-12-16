module

public import ConvexUnfolding.Nets.Canonical.WActualRowTransfer
public import ConvexUnfolding.Nets.Canonical.WTableMargins

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Positive canonical comparison rows at the selected guard profile

All encoded A and B rows in the zero-normalized W run have positive
first-order margins at the actual reference heights. Physical development
and coverage of the comparison pairs are separate geometric obligations.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Canonical

open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.PropW ConvexUnfolding.SectionI.PropW.Rows
open ConvexUnfolding.SectionC.DyadicBounds

noncomputable section

theorem w_actual_pure_a (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (ch : List Nat) (hm : ch∈rpA) (c : Nat) (hc : c∈ch) :
    rowMargin (srcT x)/2<rowC fcA (fieldAt fcA stepsA (wSelectedHeight x o)) c :=
  w_actual_row_margin H x src hx o hr fcA wDepthA stepsA w_step_A c (w_table_pure_margin x o ch hm c hc)

theorem w_actual_eta_a (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (e : EtaRec) (he : e∈etListA) :
    rowMargin (srcT x)/2<rowC fcA (fieldAt fcA stepsA (wSelectedHeight x o)) e.1 :=
  w_actual_row_margin H x src hx o hr fcA wDepthA stepsA w_step_A e.1
    (w_table_eta_margin H x src hx o hr e he)

theorem w_actual_virtual_a (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (v : VRow) (hv : v∈vrListA) :
    rowMargin (srcT x)/2<vrC (fieldAt fcA stepsA (wSelectedHeight x o)) v :=
  w_actual_virtual_margin H x src hx o hr v hv (w_table_virtual_margin H x src hx o hr v hv)

end
end ConvexUnfolding.SectionJ.Canonical

#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_pure_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_pure_b
#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_eta_a
#print axioms ConvexUnfolding.SectionJ.Canonical.w_actual_virtual_a
