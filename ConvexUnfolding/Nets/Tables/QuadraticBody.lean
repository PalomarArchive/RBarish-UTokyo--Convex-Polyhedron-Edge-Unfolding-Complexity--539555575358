module

public import ConvexUnfolding.Nets.Tables.QuadraticFit
public import ConvexUnfolding.Nets.Tables.QuadraticBounds
public import ConvexUnfolding.Nets.Registered.BodyFinal
public import ConvexUnfolding.Nets.Body.MacroRegFacts
public import ConvexUnfolding.Nets.PropW.Instance
public import ConvexUnfolding.Nets.Assembly.AsmProgram

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Concrete registered programs with a quadratic annotation budget

constructor/{MacroRegFacts,RegFactsAll}.lean, x1_program/Instance.lean,
asm_program/AsmProgram.lean.

The macro and annotation bounds are proved CON3 bounds. The annotation constants
are fixed by an unconditional choice from the proved quadratic statement;
REG's already justified squeeze-size choice is also retained. All program
running-time statements are unconditional. Body and X1
meaning depend only on the original `RegCoverAll` syntax proposition; that
proposition is not assumed as a structure field or asserted here. The old
`Reg.bodyW` and `Reg.budEF` remain unchanged and are not identified with these
new programs.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Registered

open Complexity
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps

noncomputable section

/-- The existing budget arithmetic accepts the sum of the jet and annotation
quadratic coefficients, with the constant annotation term in its old slot. -/
noncomputable def budEQ : W → W :=
  Reg.quadW (Reg.cEOf Reg.c1F (Reg.cKOf Reg.sizeK.1) macroCQ (annCJQ+annCUQ))
    (Reg.dEOf Reg.c1F Reg.d1F (Reg.dKOf Reg.sizeK.2) macroUQ macroCQ annDUQ annDJQ)

theorem budEQ_polyTime : PolyTime budEQ := Reg.quadW_polyTime _ _

theorem evalFitGQ (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    Reg.EvalFitG Reg.constructW budEQ Ext.coeffHeight :=
  Reg.evalFitG_of Reg.constructW budEQ Ext.coeffHeight macroUQ macroCQ Reg.c1F Reg.d1F
    (Reg.cKOf Reg.sizeK.1) (Reg.dKOf Reg.sizeK.2) macro_facts_explicit Reg.regBits_final
    Reg.kBound_final hcov
    (fun a => (Reg.budE_both Reg.c1F Reg.d1F (Reg.cKOf Reg.sizeK.1) (Reg.dKOf Reg.sizeK.2)
      macroUQ macroCQ annDUQ (annCJQ+annCUQ) annDJQ a).1)

theorem evalFitAQ (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    Reg.EvalFitA Reg.constructW budEQ Ext.coeffHeight :=
  evalFitA_of_quad Reg.constructW budEQ Ext.coeffHeight macroUQ macroCQ
    annCUQ annDUQ annCJQ annDJQ macro_facts_explicit annotation_facts hcov
    (fun a => (Reg.budE_both Reg.c1F Reg.d1F (Reg.cKOf Reg.sizeK.1) (Reg.dKOf Reg.sizeK.2)
      macroUQ macroCQ annDUQ (annCJQ+annCUQ) annDJQ a).2)

theorem evalFitCQ (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    Reg.EvalFitC Reg.constructW budEQ Ext.coeffHeight :=
  Reg.evalFitC_of_A (evalFitAQ hcov)

/-- An additive body program using the proved quadratic annotation bound. -/
noncomputable def bodyWQ : W → W := Reg.bodyW4 Reg.piecesFinal Reg.budKF budEQ

theorem bodyWQ_polyTime : PolyTime bodyWQ :=
  Reg.bodyW4_polyTime Reg.piecesFinal Reg.budKF budEQ Reg.piecesFinal_polyTime
    Reg.budKF_polyTime budEQ_polyTime

theorem bodyWQ_meaning (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    BodyMeaning bodyWQ Reg.encodeData (Con.bodyData Ext.coeffHeight) :=
  Reg.bodyW4_meaning5 Reg.piecesFinal Reg.budKF budEQ (Reg.piecesFinal_specs _)
    Reg.kBound_final (evalFitGQ hcov) (evalFitAQ hcov)

theorem bodyWQ_contract (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    PolyTime bodyWQ ∧ EncodeSpec Reg.encodeData ∧
      BodyMeaning bodyWQ Reg.encodeData (Con.bodyData Ext.coeffHeight) :=
  ⟨bodyWQ_polyTime,Reg.encodeData_spec,bodyWQ_meaning hcov⟩

noncomputable def x1WQ : W → W := Ext.x1W' Reg.constructW budEQ

theorem x1WQ_polyTime : PolyTime x1WQ :=
  Ext.x1W'_polyTime Reg.constructW budEQ Reg.constructW_polyTime_all budEQ_polyTime

theorem x1RefFitQ (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    X1W.X1RefFit Reg.constructW budEQ :=
  X1W.x1RefFit_of_evalFitC Reg.constructW budEQ (evalFitCQ hcov)

theorem x1WQ_meaning (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      (x1WQ (pairWords x e)).headD false=Ext.x1 Ext.coeffHeight x e :=
  Ext.x1W'_meaning Reg.constructW budEQ (Reg.constructW_spec_all _) (x1RefFitQ hcov)

/-- The observation used to meet the assembly interfaces on all source words. -/
noncomputable def x1ObservationQ (x e : W) : Bool := (x1WQ (pairWords x e)).headD false

theorem x1ObservationQ_spec (x e : W) :
    (x1WQ (pairWords x e)).headD false=x1ObservationQ x e := rfl

theorem x1ObservationQ_geometric (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      x1ObservationQ x e=Ext.x1 Ext.coeffHeight x e :=
  x1WQ_meaning hcov

noncomputable def weakExteriorQ : W → W := Ext.extWOfP x1WQ (Ext.x2WOf Ext.asmW) bodyWQ

theorem weakExteriorQ_polyTime : PolyTime weakExteriorQ :=
  Ext.extWOfP_polyTime x1WQ (Ext.x2WOf Ext.asmW) bodyWQ x1WQ_polyTime
    (Ext.x2WOf_polyTime Ext.asmW Ext.asmW_polyTime) bodyWQ_polyTime

theorem weakExteriorQ_decodes : ExtDecodes weakExteriorQ :=
  Ext.extWOfP_decodes x1WQ (Ext.x2WOf Ext.asmW) bodyWQ

theorem weakExteriorQ_meaning (hcov : Reg.RegCoverAll Reg.constructW Ext.coeffHeight) :
    ∀ x src e, BinarySource.parse x=some src →
      SectionH.Reduction.Geometry.extAccOf weakExteriorQ x e=
        (SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e &&
          Ext.accP (Ext.x1 Ext.coeffHeight) bodyWQ x e) :=
  Ext.extWOf_x1_meaning Reg.constructW (Reg2.vertWOf Reg3.labelsW) budEQ Ext.asmW bodyWQ
    (Reg.constructW_spec_all _) (Reg2.vertWOf_spec' _ Reg3.labelsW_specU)
    (x1RefFitQ hcov) Ext.asmW_spec

end
end ConvexUnfolding.SectionJ.Registered

#print axioms ConvexUnfolding.SectionJ.Registered.macro_facts
#print axioms ConvexUnfolding.SectionJ.Registered.annotation_facts
#print axioms ConvexUnfolding.SectionJ.Registered.evalFitAQ
#print axioms ConvexUnfolding.SectionJ.Registered.bodyWQ_polyTime
#print axioms ConvexUnfolding.SectionJ.Registered.bodyWQ_meaning
#print axioms ConvexUnfolding.SectionJ.Registered.x1RefFitQ
#print axioms ConvexUnfolding.SectionJ.Registered.x1WQ_meaning
#print axioms ConvexUnfolding.SectionJ.Registered.weakExteriorQ_meaning
