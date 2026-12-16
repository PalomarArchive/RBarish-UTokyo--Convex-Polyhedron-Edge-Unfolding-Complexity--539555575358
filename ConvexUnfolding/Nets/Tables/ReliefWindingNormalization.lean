module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseProjection
public import ConvexUnfolding.Nets.Tables.ReliefCoarseFloorProjection
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Affine target dependence of a normalized coarse row
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionI.ReliefSelection

set_option maxRecDepth 12000

def scaleRow (z : Rat) (r : Row) : Row := (r.1,r.2.1,scale2 z r.2.2)

theorem scale_row_value (P : Nat → Q2) (H : Nat → Rat) (n : Rat) (O : Q2) (N : Nat) (e : W)
    (f g : Nat) (r : Row) (z : Rat) :
    rowValue P H n O N e f g (scaleRow z r)=z*rowValue P H n O N e f g r := by
  dsimp only [scaleRow,rowValue,det2,scale2]; grind

theorem normalized_box (d : Q2) : Box (normalized d) 1 := by
  let m := max d.1.abs d.2.abs
  have ha : d.1.abs≤m := by dsimp only [m]; rw [Rat.max_def]; split <;> grind
  have hb : d.2.abs≤m := by dsimp only [m]; rw [Rat.max_def]; split <;> grind
  have hm : 0≤m := Rat.le_trans Rat.abs_nonneg ha
  have mag (u : Rat) (hu : u.abs≤m) : Bounded u m := by
    unfold Rat.abs at hu; split at hu <;> unfold Bounded <;> grind
  have coord (u : Rat) (hu : u.abs≤m) : Bounded (1/m*u) 1 := by
    by_cases h : m=0
    · rw [h]; rw [show (1:Rat)/0=0 by decide +kernel,Rat.zero_mul]; exact ⟨by decide,by decide⟩
    have hp : 0<m := Rat.lt_of_le_of_ne hm (Ne.symm h)
    have h1 := mag u hu
    have p : (1:Rat)/m≥0 := Rat.le_of_lt (inverse_positive _ hp)
    have t := Rat.mul_le_mul_of_nonneg_left h1.1 p
    have t' := Rat.mul_le_mul_of_nonneg_left h1.2 p
    rw [Rat.mul_neg,Rat.div_mul_cancel h] at t
    rw [Rat.div_mul_cancel h] at t'
    exact ⟨t,t'⟩
  have x := coord _ ha
  have y := coord _ hb
  unfold normalized normalization
  split
  · exact ⟨x,y⟩
  · change Box (scale2 (1/ -m) d) 1
    have en : 1/ -m= -(1/m) := by
      by_cases hm0 : m=0
      · rw [hm0]; decide +kernel
      have hm1 : -m≠0 := by grind
      have he := Rat.div_mul_cancel (a:=1) hm1
      have he' := Rat.div_mul_cancel (a:=1) hm0
      calc
        _ = (1/ -m)*((1/m)*m) := by rw [he',Rat.mul_one]
        _ = _ := by rw [Rat.mul_neg] at he; grind
    simp only [en,scale2,Rat.neg_mul,Box,Bounded] at x y ⊢
    grind

def basisResponse (R : (Nat → Rat) → Rat) (b : Nat) : Rat :=
  if b=0 then R coarseRaw else R (rawHat (b-1))-R (fun _ => 0)

theorem exact_target_terms (h : Nat → Rat) (T : Nat) :
    let v := projected h
    v.1+v.2/(T:Rat)=h 0+h 1*(baselineFactor 0*desired 0 T)+
      h 2*(baselineFactor 1*desired 1 T)+h 3*(baselineFactor 2*desired 2 T) := by
  intro v
  dsimp only [v,projected,desired,eta]
  simp only [Rat.div_def,Rat.inv_mul_rev]
  grind

theorem scaled_model_error (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (T : Nat) (hT : 1≤T)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (r : Row) (hr : IsRow P N e f g r)
    (ha : r.1<3) (hb : r.2.1<3) (z : Rat) (hbox : Box (scale2 z r.2.2) 1) :
    let R := fun F => rowValue P (templateLift N F) nuC circumC N e f g (scaleRow z r)
    let v := projected (basisResponse R)
    Bounded (v.1+v.2/(T:Rat)-R (selectedCoarse T)) (radius 1000*(1/(T:Rat))) := by
  intro R v
  let Q := fun F => rowValue P (templateLift N F) nuC circumC N e f g r
  let b := fun i => baselineRelief i T
  let delta := fun i => R (rawHat i)-R (fun _ => 0)
  have scaled (K : Nat → Rat) : R K=z*Q K := scale_row_value _ _ _ _ _ _ _ _ _ _
  have expand : R (selectedCoarse T)=R coarseRaw+b 0*b 0*delta 0+b 1*b 1*delta 1+b 2*b 2*delta 2 := by
    let u := fun i => Q (rawHat i)-Q (fun _ => 0)
    have e0 : Q (selectedCoarse T)=Q coarseRaw+b 0*b 0*u 0+b 1*b 1*u 1+b 2*b 2*u 2 :=
      coarse_row_expansion P N hN e hP hd nuC circumC b f g r hr
    dsimp only [delta]
    simp only [scaled,e0,u]
    grind
  have err := floor_projection_error P N hN e hP hd T hT f g hf hg (scaleRow z r) ha hb hbox
  let corr := fun i => (baselineFactor i*desired i T-b i*b i)*delta i
  change Bounded (corr 0+corr 1+corr 2) _ at err
  have ideal := exact_target_terms (basisResponse R) T
  change v.1+v.2/(T:Rat)=R coarseRaw+delta 0*(baselineFactor 0*desired 0 T)+
    delta 1*(baselineFactor 1*desired 1 T)+delta 2*(baselineFactor 2*desired 2 T) at ideal
  rw [ideal,expand]
  have eq : R coarseRaw+delta 0*(baselineFactor 0*desired 0 T)+delta 1*(baselineFactor 1*desired 1 T)+
      delta 2*(baselineFactor 2*desired 2 T)-(R coarseRaw+b 0*b 0*delta 0+b 1*b 1*delta 1+b 2*b 2*delta 2)=
      corr 0+corr 1+corr 2 := by dsimp only [corr]; grind
  rw [eq]
  exact err

theorem normalized_model_error (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (T : Nat) (hT : 1≤T)
    (f g : Nat) (hf : f<1797) (hg : g<1797) (r : Row) (hr : IsRow P N e f g r)
    (ha : r.1<3) (hb : r.2.1<3) :
    let z := 1/normalization r.2.2
    let R := fun F => rowValue P (templateLift N F) nuC circumC N e f g (scaleRow z r)
    let v := projected (basisResponse R)
    Bounded (v.1+v.2/(T:Rat)-R (selectedCoarse T)) (radius 1000*(1/(T:Rat))) :=
  scaled_model_error P N hN e hP hd T hT f g hf hg r hr ha hb _ (normalized_box _)

#print axioms normalized_model_error
end ConvexUnfolding.SectionK.ReliefPackets.Winding
