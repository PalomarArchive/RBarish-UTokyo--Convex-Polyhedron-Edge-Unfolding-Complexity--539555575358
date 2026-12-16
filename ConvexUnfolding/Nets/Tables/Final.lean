module

public import ConvexUnfolding.Nets.Tables.QuadraticBody
public import ConvexUnfolding.Nets.Tables.CoverAll

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Unconditional concrete body and X1 program contracts

The actual compiler coverage theorem discharges the sole premise of the new
quadratic-budget program adapters. The body has the existing constructor's
meaning and the X1 observation agrees with geometric X1 on every valid source
word. The total all-input observation identity is already definitional.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open Complexity
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps

theorem evalFitGQ_final : Reg.EvalFitG Reg.constructW budEQ Ext.coeffHeight :=
  evalFitGQ (regCoverAll Ext.coeffHeight)

theorem evalFitAQ_final : Reg.EvalFitA Reg.constructW budEQ Ext.coeffHeight :=
  evalFitAQ (regCoverAll Ext.coeffHeight)

theorem evalFitCQ_final : Reg.EvalFitC Reg.constructW budEQ Ext.coeffHeight :=
  evalFitCQ (regCoverAll Ext.coeffHeight)

theorem bodyWQ_meaning_final :
    BodyMeaning bodyWQ Reg.encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyWQ_meaning (regCoverAll Ext.coeffHeight)

theorem bodyWQ_contract_final : PolyTime bodyWQ ∧ EncodeSpec Reg.encodeData ∧
    BodyMeaning bodyWQ Reg.encodeData (Con.bodyData Ext.coeffHeight) :=
  bodyWQ_contract (regCoverAll Ext.coeffHeight)

theorem x1RefFitQ_final : X1W.X1RefFit Reg.constructW budEQ :=
  x1RefFitQ (regCoverAll Ext.coeffHeight)

theorem x1WQ_meaning_final :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      (x1WQ (pairWords x e)).headD false=Ext.x1 Ext.coeffHeight x e :=
  x1WQ_meaning (regCoverAll Ext.coeffHeight)

theorem x1ObservationQ_geometric_final :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      x1ObservationQ x e=Ext.x1 Ext.coeffHeight x e :=
  x1ObservationQ_geometric (regCoverAll Ext.coeffHeight)

theorem weakExteriorQ_meaning_final :
    ∀ x src e, BinarySource.parse x=some src →
      SectionH.Reduction.Geometry.extAccOf weakExteriorQ x e=
        (SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e &&
          Ext.accP (Ext.x1 Ext.coeffHeight) bodyWQ x e) :=
  weakExteriorQ_meaning (regCoverAll Ext.coeffHeight)

end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.evalFitAQ_final
#print axioms ConvexUnfolding.SectionJ.Registered.bodyWQ_contract_final
#print axioms ConvexUnfolding.SectionJ.Registered.x1RefFitQ_final
#print axioms ConvexUnfolding.SectionJ.Registered.x1WQ_meaning_final
#print axioms ConvexUnfolding.SectionJ.Registered.weakExteriorQ_meaning_final
