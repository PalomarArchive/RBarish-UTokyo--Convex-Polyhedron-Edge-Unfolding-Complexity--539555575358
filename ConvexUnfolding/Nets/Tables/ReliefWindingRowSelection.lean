module
public import ConvexUnfolding.Nets.Tables.ReliefWindingActualRecord
public import ConvexUnfolding.Nets.Tables.ReliefCaseBinding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Selecting the checked record for each actual emitted contact row
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ReliefWalk ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds

set_option maxRecDepth 16000

theorem emitted_record_from_steps {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (law : basisStepLaw P N e s)
    (slopes : ∀ b, b<4 → ∀ q, q<1797 → capG P (templateLift N (basicHeight b)) N (layoutOf P N e) q=slope (s q) q b) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (T : Nat) (hT : 1≤T) :
    let a := pack (s f) f r.1
    let b := pack (s g) g r.2.1
    ∃ c xs ys o k z, (c=1 ∨ c=2) ∧
      Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) xs ∧
      Trail (placedAdj P N e s (s g)) (faceId s (bridgeFace 0)) (faceId s g) ys ∧
      (∀ i, i<29 → let n : Int := ((turnBound[i]?.getD 0:Nat):Int);
        -n≤difference xs ys i ∧ difference xs ys i≤n) ∧
      rankOf a=rankOf b ∧ k<3 ∧ z≠0 ∧ scale2 z r.2.2=normalized (caseAxis a b o k) ∧
      (caseValid a b o k c 0=true ∨
        (f<561 ∧ g<561 ∧ r.2.2.2=0 ∧ ∃ (w : Nat) (hi : r.1<3), w<2 ∧ tableCorner P N e f ⟨r.1,hi⟩=fpPt w)) ∧
      (let v := recordValue (s f) f c (s g) g 0 (pointOf a) (normalized (caseAxis a b o k)) (difference xs ys)
       let yh := rowValue P (templateLift N (selectedCoarse T)) nuC circumC N e f g (scaleRow z r)
       Bounded (v.1+v.2/(T:Rat)+yh) (radius 1000*(1/(T:Rat)))) := by
  intro a b
  obtain ⟨hf,hg,ha,hb,common,_⟩ := isRow_geometry P N e hP f g r hr
  have chart : ChartLaws N e s := fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩
  obtain ⟨c,xs,hc,tx⟩ := trail_on_sheets P N e hN hd s chart f hf
  obtain ⟨d,ys,hd',ty⟩ := trail_on_sheets P N e hN hd s chart g hg
  have path {f c es} (ht : Trail (placedAdj P N e s (s f)) (faceId s (bridgeFace c)) (faceId s f) es)
      (hc : c<3) (hf : f<1797) : Reach (ModelAdj P N e) (bridgeFace c) f := by
    have rlt : bridgeFace c<1797 := Nat.lt_trans (port_faces_upper c hc) (by decide)
    simpa only [faceId_mod s _ rlt,faceId_mod s f hf] using trail_model ht
  have pc := path tx hc hf
  have pd := path ty hd' hg
  obtain ⟨hc',rfl,same,o,k,t,hk,ht,dir,alt⟩ := emitted_case hs hP hN hd f g r hr c d hc hd' pc pd
  obtain ⟨_,_,af,bg⟩ := emitted_root_ports hN hd f g r hr c 0 hc (by decide) pc pd
  have ne : component N e (faceId s f)≠component N e (faceId s g) := by
    simp only [component,faceId_mod s f hf,faceId_mod s g hg,af,bg]; decide
  let i : Fin 3 := ⟨r.1,ha⟩
  let l : Fin 3 := ⟨r.2.1,hb⟩
  have pf : tableCorner P N e f i=pointOf a :=
    (nominal_corner_table P N e f i).symm.trans (packed_point_corner hs f hf i).symm
  have samePt : tableCorner P N e f i=tableCorner P N e g l := by
    rw [←nominal_corner_table,←nominal_corner_table,ExteriorPorts.located_corner,ExteriorPorts.located_corner]; exact common
  let z := 1/t
  have prod : z*t=1 := Rat.div_mul_cancel ht
  have nz : z≠0 := fun hz => by rw [hz,Rat.zero_mul] at prod; contradiction
  have ed : scale2 z r.2.2=normalized (caseAxis a b o k) := by
    rw [dir]
    apply Prod.ext <;> dsimp only [scale2] <;> rw [←Rat.mul_assoc,prod,Rat.one_mul]
  have box : Box (scale2 z r.2.2) 1 := ed ▸ normalized_box _
  have err := actual_record_error hN hP hd hs law slopes
    f g c 0 hf hg hc (by decide) xs ys tx ty r hr ha hb (pointOf a) pf (samePt.symm.trans pf) T hT z box
  refine ⟨c,xs,ys,o,k,z,hc',tx,ty,fun i hi => component_coefficients hd tx ty ne i hi,
    same,hk,nz,ed,alt,?_⟩
  change Bounded ((recordValue _ _ _ _ _ _ _ (scale2 z r.2.2) _).1+
    (recordValue _ _ _ _ _ _ _ (scale2 z r.2.2) _).2/(T:Rat)+_) _ at err
  rwa [ed] at err

#print axioms emitted_record_from_steps
end ConvexUnfolding.SectionK.ReliefPackets.Winding
