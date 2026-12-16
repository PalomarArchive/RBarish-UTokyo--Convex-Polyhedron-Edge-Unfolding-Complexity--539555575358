module
public import ConvexUnfolding.Nets.Tables.ReliefWindingActualHinge
public import ConvexUnfolding.Nets.Tables.ReliefWindingRowSelection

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

theorem emitted_winding_record {P N e s} (hN : 0<N) (hP : FootprintAt P N) (hd : decode N e=true)
    (hs : ChartData P N e s) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) (T : Nat) (hT : 1≤T) :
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
       Bounded (v.1+v.2/(T:Rat)+yh) (radius 1000*(1/(T:Rat)))) :=
  emitted_record_from_steps hN hP hd hs (decoded_basis_step hN hP hd hs) (actual_basis_slopes hP hd hs) f g r hr T hT

#print axioms emitted_winding_record
end ConvexUnfolding.SectionK.ReliefPackets.Winding
