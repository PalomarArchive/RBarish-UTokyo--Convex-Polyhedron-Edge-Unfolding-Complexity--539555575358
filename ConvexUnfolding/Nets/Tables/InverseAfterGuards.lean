module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootConsequences
public import ConvexUnfolding.Nets.Tables.RootMassStars
public import ConvexUnfolding.Nets.Tables.RootMassScale
public import ConvexUnfolding.Nets.Unfoldings.SourceCutBeforeD2

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Inverse decoding and both load tests after the guard rejections

The interpolation scale is obtained on the same field as the cut score.
The root rejection precedes the active-baseline test.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootMass
open ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionK.RootCutGeometry

theorem actual_root_budget (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (m : W) (hc : MaskAdapter.check (Labels.mesh x) m=true) : RootBudgetFor x m := by
  intro o href ord U hord hs hu S hSn hDom
  let N := srcN x
  let T := srcT x
  let Cv := Con.Cv o
  let F := power (massExponent Cv N)
  let lam := radius (cutExponent Cv N T)
  obtain ⟨_,htarget,_,_,_,_,_,ht,_⟩ := Con.source_link x src hx
    (SectionB.FiniteSchedule.compressionBits (Ext.coeffHeight x))
    (1/power (SectionB.FiniteSchedule.reliefExponent (Ext.coeffHeight x))) o href
  rw [htarget] at ht
  have hr := (Fib.RT.valid_of_check _ _ hc).2
  have hcount := Nat.le_of_eq (Labels.record_count x src hx m hr)
  have hreserve := root_side_reserve Ext.coeffHeight x src hx o href _
    (body7_depth_bound Ext.coeffHeight x o _ hcount)
  have hmass := literal_mass x src hx m o href U S hSn hDom
    (literal_strain x src hx m hr o ord U hord hs hu)
  obtain ⟨hF,hpos,hhalf,hμ⟩ := cut_interpolation Cv N T (by change 0<srcT x; omega)
  have hF' : 0≤F := power_nonneg _
  refine ⟨F,lam,hF,hpos,hhalf,hreserve,hμ,Rat.le_trans hmass ?_⟩
  change F≤24*F
  grind

theorem inverse_after_guards
    (hg : ∀ x src, BinarySource.parse x=some src → ∀ m : W,
      m.length=(Labels.mesh x).edges.length → MaskAdapter.check (Labels.mesh x) m=true →
      ∀ j, j<13 → ¬H1Cert.GuardConnected (srcN x) m j) :
    Fib.DecodedSpec Labels.mesh ∧ H2aSpec Labels.mesh ∧ H2bSpec Labels.mesh := by
  obtain ⟨ha,hd⟩ := actual_h2a_and_decode
    (fun x src hx m hm hc => Saturation.accepted_beforeD2 x src hx m hm hc (hg x src hx m hm hc))
    (fun x src hx m _ hc => actual_root_budget x src hx m hc)
  exact ⟨hd,ha,Development.SourceCut.h2b_of_guard_disconnections hg⟩

#print axioms inverse_after_guards
end ConvexUnfolding.SectionK.RootMass
