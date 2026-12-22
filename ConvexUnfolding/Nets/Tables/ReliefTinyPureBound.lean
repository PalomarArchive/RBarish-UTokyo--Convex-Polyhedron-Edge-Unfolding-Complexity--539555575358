module
public import ConvexUnfolding.Nets.Tables.ReliefCoarsePath
public import ConvexUnfolding.Nets.Tables.ReliefPacketAxis
public import ConvexUnfolding.Nets.Heights.Localize

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Quadratic bound for the pure tiny field relative to the flat field

The root phases cancel between the two fields. Each traversed hinge then
contributes only quadratic products of the tiny gradient.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

private theorem flatG (P : Nat → Q2) (N : Nat) (e : W) (q : Nat) :
  capG P (fun _ => 0) N (layoutOf P N e) q=(0,0) := Ext.gradient_zero _ _ _ rfl rfl rfl

private theorem strain_zero (p : Q2) : HGT.strain (0,0) p=(0,0) := by
  simp only [HGT.strain,dot2,scale2,Rat.zero_mul,Rat.add_zero,Rat.div_def,Rat.mul_zero]

private theorem pure_pair (P : Nat → Q2) (K : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (M : Rat) (hG : ∀ q, q<1797 → Magn M (capG P K N (layoutOf P N e) q))
    (q : Nat) (hq : q<1797) :
    let u := nominalPair P K nu O N e q
    let v := nominalPair P (fun _ => 0) nu O N e q
    closePair (M*M) 1797 u v := by
  let L := layoutOf P N e
  let U := nominalPair P K nu O N e
  let V := nominalPair P (fun _ => 0) nu O N e
  let G := capG P K N L
  have hM := qsq_nonneg M
  obtain ⟨i,hi,hpath⟩ := decoded_model_reach P N hN e hd q hq
  have hir := Nat.lt_trans (port_faces_upper i hi) (show 561<1797 by decide)
  apply finite_reach_bound 1797 (bridgeFace i) q (ModelAdj P N e) (fun n f => closePair (M*M) n (U f) (V f)) hir _ _ _ _ hpath
  · intro a b h
    obtain ⟨_,_,_,hb,_⟩ := model_step_point P N e hN hP hd a b h
    exact hb
  · let p := lP P N L i
    have hp : Magn 8 p := by
      unfold p
      rw [lP_small_footprint P N e hP i (by omega)]
      have hh := box_mono _ 2 8 (footprint_box i (by omega)) (by decide)
      exact ⟨zeroGrid hh.1,zeroGrid hh.2⟩
    let ph := (sourcePhases (lP P N L) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD i (0,(0,0))
    have hv := vector_strain (hG _ hir) hp
    change closePair (M*M) 1 ((fieldOf P K nu O N e (bridgeFace i)).getD _) ((fieldOf P (fun _ => 0) nu O N e (bridgeFace i)).getD _)
    rw [bridge_nominal_coeff P K N hN e hd nu O i hi,bridge_nominal_coeff P (fun _ => 0) N hN e hd nu O i hi,Option.getD_some]
    change ScalarBox 0 ((1:Rat)*(8*(M*M))) (ph.1-ph.1) ∧ Magn ((1:Rat)*(192*(M*M)))
      (sub2 (sub2 ph.2 (HGT.strain (G _) p)) (sub2 ph.2 (HGT.strain (capG P (fun _ => 0) N L _) p)))
    rw [flatG,strain_zero,Rat.sub_self]
    have he (a b : Q2) : sub2 (sub2 a b) (sub2 a (0,0))=(-b.1,-b.2) := by apply Prod.ext <;> simp only [sub2] <;> grind
    rw [he]
    have hneg : Magn (M*M*8) (-(HGT.strain (G (bridgeFace i)) p).1,-(HGT.strain (G (bridgeFace i)) p).2) :=
      ⟨zeroGrid hv.1.neg.magnitude,zeroGrid hv.2.neg.magnitude⟩
    exact ⟨ScalarBox.zero 0 _ (by grind),hneg.mono (by grind)⟩
  · intro a b f hab h
    have hab' := Rat.natCast_le_natCast.mpr hab
    exact ⟨h.1.mono (Rat.mul_le_mul_of_nonneg_right hab' (by grind)),h.2.mono
      (Rat.mul_le_mul_of_nonneg_right hab' (by grind))⟩
  · intro n f g hb he
    obtain ⟨p,hp,hf,hg,step⟩ := model_step_point P N e hN hP hd f g he
    have H0 := (step K nu O).1
    have H1 := (step K nu O).2
    have Z0 := (step (fun _ => 0) nu O).1
    have Z1 := (step (fun _ => 0) nu O).2
    simp only [flatG,shiftIncrement,strain_zero,det2,Rat.zero_mul,Rat.sub_self,Rat.div_def,
      scale2,add2,sub2,Rat.add_zero] at Z0 Z1
    have hdet := (vector_det (hG f hf) (hG g hg)).half
    have hD : ScalarBox 0 (M*M) (det2 (G f) (G g)/2) := (zeroGrid hdet.magnitude).mono (by grind)
    have vham := vector_strain (hG f hf) hp
    have vhbm := vector_strain (hG g hg) hp
    have va : Magn (M*M*8) (HGT.strain (G f) p) := ⟨zeroGrid vham.1.magnitude,zeroGrid vham.2.magnitude⟩
    have vb : Magn (M*M*8) (HGT.strain (G g) p) := ⟨zeroGrid vhbm.1.magnitude,zeroGrid vhbm.2.magnitude⟩
    have hx := vector_scale hD (vector_J hp)
    have vc : Magn ((M*M)*8) (scale2 (det2 (G f) (G g)/2) (J2 p)) :=
      ⟨zeroGrid hx.1.magnitude,zeroGrid hx.2.magnitude⟩
    have ht := vector_add (vector_sub va vb) vc
    have hT : Magn (24*(M*M)) (shiftIncrement (G f) (G g) p) :=
      ⟨(zeroGrid ht.1.magnitude).mono (by grind),(zeroGrid ht.2.magnitude).mono (by grind)⟩
    have ho : (U g).1-(V g).1=((U f).1-(V f).1)-(det2 (G f) (G g)/2) := by
      rw [show (U g).1=_ from H0,show (V g).1=_ from Z0]; grind
    have htr : sub2 (U g).2 (V g).2=add2 (sub2 (U f).2 (V f).2) (shiftIncrement (G f) (G g) p) := by
      rw [show (U g).2=_ from H1,show (V g).2=_ from Z1]
      apply Prod.ext <;> simp only [sub2,add2] <;> grind
    unfold closePair
    rw [ho,htr]
    exact ⟨(hb.1.sub hD).mono (by simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind),
      (show Magn _ (add2 _ _) from vector_add hb.2 hT).mono (by simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind)⟩

theorem pure_velocity (P : Nat → Q2) (K : Nat → Rat) (nu : Rat) (O : Q2)
    (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N) (hd : decode N e=true)
    (M : Rat) (hG : ∀ q, q<1797 → Magn M (capG P K N (layoutOf P N e) q))
    (q : Nat) (hq : q<1797) (a : Fin 3) :
    Magn (500000*(M*M)) (sub2 (nominalCorners P K nu O N e q a) (nominalCorners P (fun _ => 0) nu O N e q a)) := by
  let p := tableCorner P N e q a
  let u := nominalPair P K nu O N e q
  let v := nominalPair P (fun _ => 0) nu O N e q
  let g := capG P K N (layoutOf P N e) q
  have h := pure_pair P K nu O N hN e hP hd M hG q hq
  have hb := nominal_corner_box P N e hP q hq a
  have hp : Magn 8 p := ⟨zeroGrid hb.1.magnitude,zeroGrid hb.2.magnitude⟩
  have hsame (H : Nat → Rat) : nominalCorners P H nu O N e q a=
      rigidAt (capG P H N (layoutOf P N e) q) (nominalPair P H nu O N e q) p := by
    change valueOf P H nu O N e q a.val=_
    unfold valueOf
    rw [triList_getD_corner _ _ a.isLt]
    rfl
  rw [hsame,hsame,flatG]
  have he : sub2 (rigidAt g u p) (rigidAt (0,0) v p)=add2 (HGT.strain g p)
      (add2 (sub2 u.2 v.2) (scale2 (u.1-v.1) (J2 p))) := by
    apply Prod.ext <;> simp only [rigidAt,strain_zero,HGT.killing,add2,sub2,scale2] <;> grind
  rw [he]
  have hs := vector_strain (hG q hq) hp
  have hstr : Magn (M*M*8) (HGT.strain g p) := ⟨zeroGrid hs.1.magnitude,zeroGrid hs.2.magnitude⟩
  have hm := vector_scale h.1 (vector_J hp)
  have hk : Magn (((1797:Rat)*(8*(M*M)))*8) (scale2 (u.1-v.1) (J2 p)) :=
    ⟨zeroGrid hm.1.magnitude,zeroGrid hm.2.magnitude⟩
  have hh : Magn _ (add2 _ _) := vector_add hstr (vector_add h.2 hk)
  exact hh.mono (by have := qsq_nonneg M; grind)

#print axioms pure_velocity
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
