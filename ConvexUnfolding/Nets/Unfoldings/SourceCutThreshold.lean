module

public import ConvexUnfolding.Nets.Unfoldings.SourceCutScale
public import ConvexUnfolding.Nets.Unfoldings.SourceCutError
public import ConvexUnfolding.Nets.TheoremT.RadiusThresholds

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Side-error reserve for a source cut

Use the guard and reference rows of the constructor's squeeze schedule
together. The denominator of the side margin contains three powers of the
target and two powers of the source count.
-/

@[expose] public section
namespace ConvexUnfolding.SectionJ.Development.SourceCut

open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionI.TheoremT
  ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI.Interface
  ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Fib
  ConvexUnfolding.SectionJ.TheoremT

/-- The actual finite-height threshold fits the smaller cut budget. -/
theorem c5_lt_cut_side_floor (H : W → Nat) (x : W) (src : BinarySource.Source)
    (hx : BinarySource.parse x=some src) (o : SectionD.BinarySourceAssembly.Output)
    (hr : Con.reference H x=some o) (Bw Rr : Rat) (D : Nat)
    (hBw0 : 0≤Bw) (hBw4 : Bw≤4) (hR0 : 0≤Rr)
    (hR : Rr≤16*power (bitLength (1799+2*(schedP H x o).N)))
    (hD : D<2^bitLength (1799+2*(schedP H x o).N)) :
    CT.C5 H x o Bw Rr D <
      sideFloor (schedP H x o).N (schedP H x o).T (compressionBits (schedP H x o).H) := by
  let p := schedP H x o
  obtain ⟨_,hTt,hNl,_,hNpos,_,_,hTpos,_⟩ :=
    Con.source_link x src hx (compressionBits (H x)) (1/power (reliefExponent (H x))) o hr
  have hn : 0<p.N := by show 0<srcN x; omega
  have ht : 0<p.T := by show 0<srcT x; omega
  have hxco := xco4_le7 o Bw Rr D _ hBw0 hBw4 hR0 hR (depth_power D _ hD)
  have hgamma : CT.G H x o ≤ 1 := gammaFHT_le_one (gammaExponent p) _ _ hn ht
  have hstep : tSched H x=1/power (2*squeezePower p) := by
    rw [show tSched H x=1/power (2*(Con.schedule H x).k) from PropW.squeeze_sq _,
      Con.schedule_k H x o hr]
    rfl
  unfold CT.C5
  rw [hstep]
  exact scheduled_cut_error p.N p.T p.H o.certificate.error o.certificate.domain
    (Con.Cv o) (Con.Cp o) (Con.Cp_le_Cv o) hn ht _ _ hxco hgamma

#print axioms c5_lt_cut_side_floor
end ConvexUnfolding.SectionJ.Development.SourceCut
