module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootWitness
public import ConvexUnfolding.Nets.Canonical.ConBody

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# H2(a) and the active-baseline part of the actual exterior decoder
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry

open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.SourcePatchCuts ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered

/-- The exact load conclusions after excluding the actual root witnesses, including
the case where a retained root-baseline edge removes the baseline from the sector. -/
theorem actual_h2a_and_decode
    (hPartial : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(Labels.mesh x).edges.length → MaskAdapter.check (Labels.mesh x) m=true →
      DecodeBeforeD2 (srcN x) (extPart 2697 (extPos (srcN x)) m))
    (budgets : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(Labels.mesh x).edges.length → MaskAdapter.check (Labels.mesh x) m=true →
      RootBudgetFor x m) :
    H2aSpec Labels.mesh ∧ Fib.DecodedSpec Labels.mesh := by
  apply h2a_and_decode_of_root_witnesses Labels.mesh (CanB.geoCon Ext.coeffHeight)
    (CanB.check_spec_con Ext.coeffHeight Labels.body_valid) hPartial
  intro x src hx m hm hc h3 hd o ho c hroot hbad
  exact actual_root_witness x src hx m hc h3 hd o ho c hroot hbad (budgets x src hx m hm hc)

#print axioms actual_h2a_and_decode
end ConvexUnfolding.SectionK.RootCutGeometry
