module

public import ConvexUnfolding.Nets.Assembly.Common

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Weak unfolding: concrete conditional assembly and exact open list

Seven explicit hypotheses remain. These conditional theorems are not an unconditional
classification. The counting conclusion spells out positive multiplicative, one-query
hardness for every function in #P, without changing the inherited reduction convention.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Assembly

open Complexity
open ConvexUnfolding.MachineCounting
open ConvexUnfolding.SectionI
open ConvexUnfolding.SectionI.Interface

theorem weak_reduction_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Ext.x2 (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior) :
    MultiplicativePolyReduction BinarySource.count BinaryTarget.count := by
  have hMean := body_meaning
  have hX1Observed := canonical_x1_observation hX1
  have hCanonical : CanonicalSpec weakExterior :=
    CanB.canonical_extWOfP height x1Observation x1Program (Ext.x2WOf Ext.asmW)
      bodyProgram x1Observation_spec (Ext.x2WOf_meaning Ext.asmW Ext.asmW_spec)
      body_parse CanB.decode_e0 hX1Observed hX2
  exact reduction_from_contract bodyProgram Reg.encodeData data weakExterior geo
    body_polyTime weakExterior_polyTime Reg.encodeData_spec hMean body_valid
    weakExterior_decodes hCanonical body_check
    (Fib.ua_of_parts mesh weakExterior geo body_edgeCount body_check hDecoded hH2a hH2b hUa)
    hH2a hH2b (Fib.ub_of_forward mesh weakExterior geo body_check hUb)

/-- The requested convention, still conditional on exactly the seven listed obligations. -/
theorem weak_classification_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Ext.x2 (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior) :
    NPComplete BinaryTarget.language ∧ InSharpP BinaryTarget.count ∧
      ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f BinaryTarget.count := by
  have hred := weak_reduction_of_open_hypotheses hX1 hX2 hDecoded hH2a hH2b hUa hUb
  refine ⟨(SectionG.TargetClassificationFromReduction.target_classification hred).1,
    SectionG.TargetClassificationFromReduction.target_membership.2, ?_⟩
  intro f hf
  exact MultiplicativePolyReduction.precompose_parsimonious
    (CNSVerifier.Full.cns_sharpPComplete.2 f hf) hred

/-- The inherited binary-metric corollary, with the same explicit open list. -/
theorem weak_binaryMetric_classification_of_open_hypotheses
    (hX1 : ∀ x src, BinarySource.parse x = some src → Ext.x1 height x CanB.e0 = true)
    (hX2 : ∀ x src, BinarySource.parse x = some src →
      Ext.x2 (mesh x) (srcN x) CanB.e0 = true)
    (hDecoded : Fib.DecodedSpec mesh)
    (hH2a : H2aSpec mesh)
    (hH2b : H2bSpec mesh)
    (hUa : Fib.UaForwardSpec mesh weakExterior)
    (hUb : Fib.UbForwardSpec mesh weakExterior) :
    NPComplete BinaryTarget.language ∧ BinaryMetricSharpPComplete BinaryTarget.count :=
  SectionG.TargetClassificationFromReduction.target_classification
    (weak_reduction_of_open_hypotheses hX1 hX2 hDecoded hH2a hH2b hUa hUb)

end ConvexUnfolding.SectionJ.Assembly

#check ConvexUnfolding.SectionJ.Assembly.weak_reduction_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.weak_reduction_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.weak_classification_of_open_hypotheses
#print axioms ConvexUnfolding.SectionJ.Assembly.weak_binaryMetric_classification_of_open_hypotheses
