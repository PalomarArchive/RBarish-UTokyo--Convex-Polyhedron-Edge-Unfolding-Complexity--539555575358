module

public import ConvexUnfolding.Nets.Registered.CoreAssembly4
public import ConvexUnfolding.Nets.Registered.BudgetSpecs

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The constructor with the budgeted evaluators plugged in

Module `ConvexUnfolding.Nets.Registered.WithReg4`.

The budgeted evaluators are `Reg4.pointsValW` and `Reg4.recordsValW sortLabelW`, with
`Reg4.reg4_pieces : SortLabelWSpec sortLabelW → PolyTime sortLabelW → PointsValSpec' … ∧
RecordsValSpec' … ∧ PolyTime … ∧ PolyTime …`. This module fixes those two pieces of
`CorePieces`. The other pieces are `ntW`, `constructW`, `labelsW`, `certW`, `cpcvW`, `sqW`, `vertW`,
`sortW` and `sortLabelW`.

Proved: `reg_contract4w`, the three constructor obligations of `Interface.reduction_from_contract` for
`bodyW4` (`ConvexUnfolding.Nets.Registered.CoreAssembly4`, bounded interfaces), from the other pieces'
specifications and polynomial time, `KBoundG`, `EvalFitG` and `EvalFitC`.
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.SectionI.Interface

/-- Core pieces with the budgeted evaluators. -/
def piecesWith (ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW : W → W) : CorePieces :=
  ⟨ntW,constructW,labelsW,Reg4.pointsValW,Reg4.recordsValW sortLabelW,certW,cpcvW,sqW,vertW,sortW⟩

theorem reg_contract4w (ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW budK budE : W → W)
    (pnt : PolyTime ntW) (pcon : PolyTime constructW) (plab : PolyTime labelsW) (pcert : PolyTime certW)
    (pcpcv : PolyTime cpcvW) (psq : PolyTime sqW) (pvert : PolyTime vertW) (psort : PolyTime sortW)
    (psl : PolyTime sortLabelW) (hK : PolyTime budK) (hE : PolyTime budE)
    (snt : NTSpec ntW) (scon : ConstructSpec constructW Ext.coeffHeight) (slab : LabelsSpecU labelsW)
    (scert : CertWSpec' certW) (scpcv : CpCvWSpec' cpcvW) (ssq : SqueezeWSpec sqW) (svert : VertexWSpec' vertW)
    (ssort : SortWSpec sortW) (ssl : SortLabelWSpec sortLabelW)
    (hk : KBoundG budK Ext.coeffHeight) (hfit : EvalFitG constructW budE Ext.coeffHeight)
    (hfitC : EvalFitC constructW budE Ext.coeffHeight) :
    PolyTime (bodyW4 (piecesWith ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW) budK budE) ∧
      EncodeSpec encodeData ∧
      BodyMeaning (bodyW4 (piecesWith ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW) budK budE)
        encodeData (Con.bodyData Ext.coeffHeight) := by
  obtain ⟨sp,sr,pp,pr⟩ := Reg4.reg4_pieces sortLabelW ssl psl
  have hP : (piecesWith ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW).AllPolyTime := by
    simp only [CorePieces.AllPolyTime,piecesWith]
    exact ⟨pnt,pcon,plab,pp,pr,pcert,pcpcv,psq,pvert,psort⟩
  have hS : (piecesWith ntW constructW labelsW certW cpcvW sqW vertW sortW sortLabelW).AllSpecs4
      Ext.coeffHeight := by
    simp only [CorePieces.AllSpecs4,piecesWith]
    exact ⟨snt,scon,slab,sp,sr,scert,scpcv,ssq,svert,ssort⟩
  exact reg_contract4 _ budK budE hP hK hE hS hk hfit hfitC

end ConvexUnfolding.SectionI.Reg
