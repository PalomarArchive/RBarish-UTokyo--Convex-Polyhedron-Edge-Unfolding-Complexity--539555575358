module
public import ConvexUnfolding.Nets.Obstruction.MixedLowerMassReserve
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows
public import ConvexUnfolding.Nets.Unfoldings.SourcePorts
public import ConvexUnfolding.Nets.Heights.WordPrograms

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The upper-to-bottom projection at each active root is evaluated using the
actual source curvatures of the same transported field. The error includes
both ports when they have different normalization gauges.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.SourceMassBounds
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts ConvexUnfolding.SectionK.SourceSpokes
noncomputable section

theorem actual_source_cap_projection (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (ord : Nat → Order) (U : Nat → Fin 3 → Q2)
    (s t : Triangle Rat) (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (r : Nat) (hr : r<2) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let V := sourceFrameField s t x M ord U
    let P := refP o
    (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (Labels.faceInTree x M f) ((ord f).index k)=SourceFlat.label N f k) →
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U →
    FieldStrain (2*N+1) (SourceFlat.face N P) (fun f k => refH o (SourceFlat.label N f k)) 0 V →
    rootSign r*det (lowerDirection r) (sub (V r (if r=0 then 1 else 0)) (V (2*N) (if r=0 then 0 else 1)))≤
      nuC*(ReliefSelection.baselineLoad r:Rat)*lowerLeafDot r+124*massBudget (srcT x) (compressionBits (coeffHeight x)) := by
  intro N M I V P hord hgl hs
  let u := sourceU N V
  let own := CountingPadding.owners σ
  let κ := Capped.curv N P u
  let s0 := Capped.mass (Capped.selected N own 0) κ
  let st := Capped.mass (Capped.sources N) κ
  let m0 := Capped.moment (Capped.selected N own 0) P κ
  let mt := Capped.moment (Capped.sources N) P κ
  let E := massBudget (srcT x) (compressionBits (coeffHeight x))
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  obtain ⟨_,_,cut,owner,no2,mask⟩ := forward_mask_parts x src e σ β hf
  obtain ⟨hcomp,htar,_⟩ := Con.source_link x src hf.1 _ _ o href
  have hload : SATWeights.choose o.compiled.weights (Capped.ownerMask N own 0)=srcT x := by
    rw [mask,←htar,hcomp]; exact hf.2.2.2.1
  have hs0 : Bounded (s0-nuC) E := by
    have h := Capped.reference_selected_mass coeffHeight x src hf.1 o href V hs own 0 1 (by simpa using hload)
    change Bounded (s0-1*nuC) E at h
    simpa only [Rat.one_mul] using h
  have ht := ReliefSelection.Programs.srcT_pos hf.1
  have bound := lower_source_projection r hr s0 st E m0 mt (Rat.le_of_lt (massBudget_bounds _ _ ht).1) hs0
    (Capped.reference_total_mass coeffHeight x src hf.1 o href V hs)
    (Capped.reference_selected_moment coeffHeight x src hf.1 o href V hs own 0)
    (Capped.reference_total_moment coeffHeight x src hf.1 o href V hs)
  have hn := Val.srcN_pos x src hf.1
  have hpts (v : Nat) (h : v<3) : P v=fpPt v := by
    have pt := actual_footprint coeffHeight x src hf.1 o href v (by omega)
    rwa [sourceShift_small N v (by omega)] at pt
  have hd : det2 (sub2 (P 1) (P 0)) (sub2 (P 2) (P 0))≠0 := by
    rw [hpts 1 (by decide),hpts 0 (by decide),hpts 2 (by decide)]; decide +kernel
  have ports := Capped.source_ports_from_strain N hn M own cut owner no2 P u (refH o) hd
    (reference_root_heights coeffHeight x src hf.1 o href) (reference_capped_edges_nonzero coeffHeight x src hf.1 o href)
    (capped_source_edge_strain N hn P (refH o) V hs) (source_cap_field_glue x src hf.1 M route U hgl ord hord s t)
  have hp : P r=rootPoint r := by rw [hpts r (by omega)]; rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel
  have eq (i : Nat) (hi : i<3) : sub2 (Capped.port N P u i (P r)) (Capped.port N P u 2 (P r))=
      phaseVelocity fpPt s0 st m0 mt (rootPoint r) i := by
    have v := ports i hi (P r)
    change _=phaseVelocity P s0 st m0 mt (P r) i at v
    rw [v,hp]; unfold phaseVelocity sourcePhases bary
    rw [hpts 0 (by decide),hpts 1 (by decide),hpts 2 (by decide)]
  rw [←eq _ (by unfold upperPort; split <;> decide),←eq 0 (by decide)] at bound
  have same (a b c : Q2) : sub (sub2 a c) (sub2 b c)=sub a b := by apply Prod.ext <;> simp only [sub,sub2] <;> grind only
  rw [same] at bound
  have ends := source_rigid_endpoints x src hf.1 o href V hs
  rcases (show r=0 ∨ r=1 by omega) with rfl|rfl
  · have a := (ends 2 (by decide)).2; have b := (ends 0 (by decide)).1
    change Capped.port N P u 2 (P 0)=V 0 1 at a
    change Capped.port N P u 0 (P 0)=V (2*N) 0 at b
    simpa only [show upperPort 0=2 by rfl,a,b,ite_true] using bound
  · have a := (ends 1 (by decide)).1; have b := (ends 0 (by decide)).2
    change Capped.port N P u 1 (P 1)=V 1 0 at a
    change Capped.port N P u 0 (P 1)=V (2*N) 1 at b
    simpa only [show upperPort 1=1 by rfl,a,b,show ¬(1:Nat)=0 by decide,ite_false] using bound

#print axioms actual_source_cap_projection
end
end ConvexUnfolding.SectionK.MixedFaces
