module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseTransfer
public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transport of a uniform slope error along a decoded path
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionI.HGT (strain)
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

set_option maxRecDepth 12000

theorem model_step_point (P : Nat → Q2) (N : Nat) (e : W) (hN : 0<N)
    (hP : FootprintAt P N) (hd : decode N e=true) (f g : Nat) (he : ModelAdj P N e f g) :
    ∃ A, Magn 8 A ∧ f<1797 ∧ g<1797 ∧ ∀ (H : Nat → Rat) (nu : Rat) (O : Q2),
      let K := nominalPair P H nu O N e
      let G := capG P H N (layoutOf P N e)
      (K g).1=(K f).1-det2 (G f) (G g)/2 ∧ (K g).2=add2 (K f).2 (shiftIncrement (G f) (G g) A) := by
  let L := layoutOf P N e
  have hFaces := selectedHinges_faces N e L
  obtain ⟨h,hm,hor⟩ := he
  obtain ⟨hf,hg⟩ := hFaces h hm
  obtain ⟨⟨a,b,ha,hb,hab,ha',hb'⟩,⟨c,d,hc,hd',_,hc',hd''⟩⟩ := hinge_corners P N e hd h hm
  let A := lP P N L h.2.2.1
  let B := lP P N L h.2.2.2
  have hA : VectorBox latticeDen 8 A := by
    have hp := nominal_corner_box P N e hP h.1 hf ⟨a,ha⟩
    change VectorBox latticeDen 8 (lP P N L (HGT.corner (lface L h.1) a)) at hp
    rwa [ha'] at hp
  have hne := corner_dot_ne (lP P N L) (lface L h.1) (layout_det_ne P N e hP hd h.1 hf) a b ha hb hab

  have hA' : Magn 8 A := ⟨zeroGrid hA.1.magnitude,zeroGrid hA.2.magnitude⟩
  refine ⟨A,hA',?_,?_,?_⟩
  · rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  · rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> assumption
  intro H nu O K G
  have compat := HGT.hinge_compatible (lP P N L) (lH H N L) (lface L h.1) (lface L h.2.1)
    (layout_det_ne P N e hP hd h.1 hf) (layout_det_ne P N e hP hd h.2.1 hg) a b c d ha hb hc hd'
    (ha'.trans hc'.symm) (hb'.trans hd''.symm)
  change dot2 (sub2 (G h.1) (G h.2.1)) (sub2 (lP P N L (HGT.corner (lface L h.1) b))
    (lP P N L (HGT.corner (lface L h.1) a)))=0 at compat
  rw [ha',hb'] at compat hne
  have bound := fieldOf_hinge P H nu O N e hP hd h hm (fieldWith_isSome _ _ _ _ _
    (decoded_selector_coverage P H N hN e hd h.1 hf))
  rcases hor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact coefficient_step _ _ _ _ A B compat hne bound.1 bound.2
  · have rev : dot2 (sub2 (G h.2.1) (G h.1)) (sub2 B A)=0 := by
      change dot2 (sub2 (G h.1) (G h.2.1)) (sub2 B A)=0 at compat
      simp only [dot2,sub2] at compat ⊢
      grind
    exact coefficient_step _ _ _ _ A B rev hne bound.1.symm bound.2.symm

def closePair (s : Rat) (n : Nat) (u v : Rat × Q2) :=
  ScalarBox 0 ((n:Rat)*(8*s)) (u.1-v.1) ∧ Magn ((n:Rat)*(192*s)) (sub2 u.2 v.2)

theorem pair_error (P : Nat → Q2) (H K : Nat → Rat) (N : Nat) (e : W) (hN : 0<N)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2) (s : Rat) (hs : 0≤s)
    (hg : ∀ q, q<1797 → let L := layoutOf P N e
      Magn 4 (capG P H N L q) ∧ Magn 4 (capG P K N L q) ∧
      Magn s (sub2 (capG P H N L q) (capG P K N L q)))
    (q : Nat) (hq : q<1797) : closePair s 1797 (nominalPair P H nu O N e q) (nominalPair P K nu O N e q) := by
  let L := layoutOf P N e
  let U := nominalPair P H nu O N e
  let V := nominalPair P K nu O N e
  let G := capG P H N L
  let I := capG P K N L
  obtain ⟨i,hi,hpath⟩ := decoded_model_reach P N hN e hd q hq
  have hir := Nat.lt_trans (port_faces_upper i hi) (show 561<1797 by decide)
  apply finite_reach_bound 1797 (bridgeFace i) q (ModelAdj P N e) (fun n f => closePair s n (U f) (V f)) hir _ _ _ _ hpath
  · intro f g he
    obtain ⟨_,_,_,h,_⟩ := model_step_point P N e hN hP hd f g he
    exact h
  · let pt := lP P N L i
    let ph := ((sourcePhases (lP P N L) nu (3*nu) (nu*O.1) (nu*O.2) (3*nu*O.1) (3*nu*O.2)).getD i (0,(0,0)))
    have hp : Magn 8 pt := by
      unfold pt
      rw [lP_small_footprint P N e hP i (by omega)]
      have hb := box_mono _ 2 8 (footprint_box i (by omega)) (by decide)
      exact ⟨zeroGrid hb.1,zeroGrid hb.2⟩
    have hx := hg (bridgeFace i) hir
    have hdiff := perturbed_strain hx.2.1 hx.1 (show Magn s (sub2 (I (bridgeFace i)) (G (bridgeFace i))) by
      exact ⟨by simpa only [sub2,Rat.neg_sub] using hx.2.2.1.neg,by simpa only [sub2,Rat.neg_sub] using hx.2.2.2.neg⟩) hp
    change closePair s 1 ((fieldOf P H nu O N e (bridgeFace i)).getD _) ((fieldOf P K nu O N e (bridgeFace i)).getD _)
    rw [bridge_nominal_coeff P H N hN e hd nu O i hi,bridge_nominal_coeff P K N hN e hd nu O i hi,Option.getD_some]
    change ScalarBox 0 ((1:Rat)*(8*s)) (ph.1-ph.1) ∧ Magn ((1:Rat)*(192*s))
      (sub2 (sub2 ph.2 (strain (G (bridgeFace i)) pt)) (sub2 ph.2 (strain (I (bridgeFace i)) pt)))
    have he (a b c : Q2) : sub2 (sub2 a b) (sub2 a c)=sub2 c b := by apply Prod.ext <;> simp only [sub2] <;> grind
    rw [Rat.sub_self,he]
    exact ⟨ScalarBox.zero 0 _ (by grind),hdiff.mono (by grind)⟩
  · intro a b z hab h
    have hab' := Rat.natCast_le_natCast.mpr hab
    exact ⟨h.1.mono (Rat.mul_le_mul_of_nonneg_right hab' (by grind)),h.2.mono
      (Rat.mul_le_mul_of_nonneg_right hab' (by grind))⟩
  · intro n f g hb he
    obtain ⟨p,hp,hf,hg',hh⟩ := model_step_point P N e hN hP hd f g he
    have hH := hh H nu O
    have hK := hh K nu O
    have h0 := hg f hf
    have h1 := hg g hg'
    have hD := perturbed_det h0.1 h1.2.1 h0.2.2 h1.2.2
    have hT := perturbed_shift h0.1 h1.1 h0.2.1 h1.2.1 h0.2.2 h1.2.2 hp
    have ho : (U g).1-(V g).1=((U f).1-(V f).1)-(det2 (G f) (G g)/2-det2 (I f) (I g)/2) := by
      rw [show (U g).1=_ from hH.1,show (V g).1=_ from hK.1]; grind
    have ht : sub2 (U g).2 (V g).2=add2 (sub2 (U f).2 (V f).2)
        (sub2 (shiftIncrement (G f) (G g) p) (shiftIncrement (I f) (I g) p)) := by
      rw [show (U g).2=_ from hH.2,show (V g).2=_ from hK.2]
      apply Prod.ext <;> simp only [sub2,add2] <;> grind
    unfold closePair
    rw [ho,ht]
    exact ⟨(hb.1.sub hD).mono (by simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind),
      (show Magn _ (add2 _ _) from vector_add hb.2 hT).mono (by simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind)⟩

#print axioms model_step_point
#print axioms pair_error
end ConvexUnfolding.SectionK.ReliefPackets
