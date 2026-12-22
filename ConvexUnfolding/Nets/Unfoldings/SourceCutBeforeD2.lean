module
public import ConvexUnfolding.Nets.Unfoldings.SourceCutReject
public import ConvexUnfolding.Nets.Tables.SaturationBeforeD2

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Bad-block rejection from the accepted guard disconnections

The partial exterior decoder yields the three-root source cut before the
active-baseline test. This supplies the source hypothesis of Lemma 4.8.
-/
@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.H1Cert (GuardConnected)
open ConvexUnfolding.SectionJ.Registered

theorem h2b_of_guard_disconnections
    (hguard : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(Labels.mesh x).edges.length → MaskAdapter.check (Labels.mesh x) m=true →
      ∀ j, j<13 → ¬GuardConnected (srcN x) m j) : H2bSpec Labels.mesh := by
  apply h2b_of_source_cuts
  intro x src hx m hm hc
  have hd := SectionK.Saturation.accepted_beforeD2 x src hx m hm hc (hguard x src hx m hm hc)
  obtain ⟨hs,_,ht⟩ := beforeD2_source_cut Labels.mesh (CanB.geoCon Ext.coeffHeight) (CanB.check_spec_con Ext.coeffHeight Labels.body_valid) x src hx m hm hc hd
  exact ⟨hs,ht⟩

#print axioms h2b_of_guard_disconnections
end ConvexUnfolding.SectionJ.Development.SourceCut
