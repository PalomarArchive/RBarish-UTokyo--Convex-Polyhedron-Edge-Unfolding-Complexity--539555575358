module

public import ConvexUnfolding.Nets.Assembly.Common
public import ConvexUnfolding.Nets.Strong.StrongHypotheses
public import ConvexUnfolding.Nets.Strong.PairClasses
public import ConvexUnfolding.Nets.Strong.StrongVerifier

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Strong unfolding: concrete conditional assembly and its exact hypotheses

The theorems have nine explicit hypotheses, which `ConvexUnfolding.Nets.Assembly.Classification`
supplies. The two forward U premises concern the weak exterior; the additional vertex and
unglued contact premises concern the strong exterior. No new correctness field is introduced.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly

open Complexity
open ConvexUnfolding.MachineCounting
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface

noncomputable def strongExterior : W → W :=
  Strong.Exterior.extWSOf x1Program Ext.asmW bodyProgram

theorem strongExterior_polyTime : PolyTime strongExterior :=
  Strong.Exterior.extWSOf_polyTime x1Program Ext.asmW bodyProgram
    x1_polyTime Ext.asmW_polyTime body_polyTime

theorem strongExterior_decodes : ExtDecodes strongExterior :=
  Strong.Exterior.extWSOf_decodes x1Program Ext.asmW bodyProgram

theorem strong_reduction_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Strong.Exterior.x2Plus (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior)
    (hVertex : Strong.PairClasses.VertexContactSpec mesh strongExterior)
    (hUnglued : Strong.PairClasses.UngluedContactSpec mesh strongExterior) :
    MultiplicativePolyReduction BinarySource.count Strong.StrongTarget.count := by
  have hMean := body_meaning
  have hX1Observed := canonical_x1_observation hX1
  have hParse := body_parse
  have hNG : Strong.Hyp.NGForwardSpec mesh bodyProgram :=
    Strong.AsmMatch.ngForward_body height body_valid x1Observation x1Program Ext.asmW
      bodyProgram x1Observation_spec Ext.asmW_spec hParse hUa
  have hSF : Strong.Hyp.StrongForwardSpec mesh strongExterior :=
    Strong.PairClasses.strongForward_body height body_valid x1Observation x1Program Ext.asmW
      bodyProgram x1Observation_spec Ext.asmW_spec hParse hUb hVertex hUnglued
  exact Strong.Hyp.strong_reduction_from_parts height bodyProgram Reg.encodeData
    x1Observation x1Program Ext.asmW geo body_polyTime x1_polyTime Ext.asmW_polyTime
    Reg.encodeData_spec hMean body_valid x1Observation_spec Ext.asmW_spec body_check
    hDecoded hH2a hH2b hUa hUb CanB.decode_e0 hX1Observed hX2 hNG hSF

/-- The positive multiplicative convention, with nine explicit hypotheses. -/
theorem strong_classification_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Strong.Exterior.x2Plus (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior)
    (hVertex : Strong.PairClasses.VertexContactSpec mesh strongExterior)
    (hUnglued : Strong.PairClasses.UngluedContactSpec mesh strongExterior) :
    NPComplete Strong.StrongTarget.language ∧ InSharpP Strong.StrongTarget.count ∧
      ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f Strong.StrongTarget.count := by
  have hred := strong_reduction_of_open_hypotheses
    hX1 hX2 hDecoded hH2a hH2b hUa hUb hVertex hUnglued
  refine ⟨(Strong.StrongVerifier.strong_target_classification hred).1,
    Strong.StrongVerifier.strong_inSharpP, ?_⟩
  intro f hf
  exact MultiplicativePolyReduction.precompose_parsimonious
    (CNSVerifier.Full.cns_sharpPComplete.2 f hf) hred

theorem strong_binaryMetric_classification_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Strong.Exterior.x2Plus (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior)
    (hVertex : Strong.PairClasses.VertexContactSpec mesh strongExterior)
    (hUnglued : Strong.PairClasses.UngluedContactSpec mesh strongExterior) :
    NPComplete Strong.StrongTarget.language ∧
      BinaryMetricSharpPComplete Strong.StrongTarget.count :=
  Strong.StrongVerifier.strong_target_classification
    (strong_reduction_of_open_hypotheses
      hX1 hX2 hDecoded hH2a hH2b hUa hUb hVertex hUnglued)

end ConvexUnfolding.SectionJ.Assembly

#check ConvexUnfolding.SectionJ.Assembly.strong_reduction_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.strong_reduction_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.strong_classification_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.strong_binaryMetric_classification_of_open_hypotheses
