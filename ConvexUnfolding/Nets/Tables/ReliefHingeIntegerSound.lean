module
public import ConvexUnfolding.Nets.Tables.ReliefHingeIntegralBinding
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transfer of the integral hinge checks to the original four basis fields
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding.HingeIntegral
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionK.ExteriorGrid
open Lean.Grind Std
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionK.ExteriorAtlas

private theorem cancel_scaled (p a b : Rat) (hp : p≠0) (h : p*a=p*b) : a=b := by
  have h' := congrArg (fun z => p⁻¹*z) h
  have c := Rat.inv_mul_cancel p hp
  grind

theorem change_formula (u v p : Q2) : change u v p =
    ((u.2*v.1-u.1*v.2)/2, scale2 (dot2 (sub2 u v) p / 2) (add2 u v)) := by
  apply Prod.ext
  · simp only [change,det2,Rat.div_def]; grind
  · apply Prod.ext <;> simp only [change,SectionI.HGT.strain,det2,dot2,sub2,add2,J2,scale2,Rat.div_def] <;> grind

theorem change_coordinates (D L : Rat) (d : 0<D) (l : 0<L)
    (u v p : Q2) (t : Rat × Q2) (a b n : Q2) (w : Rat × Q2)
    (u1 : D*u.1=a.1) (u2 : D*u.2=a.2) (v1 : D*v.1=b.1) (v2 : D*v.2=b.2)
    (px : L*p.1=n.1) (py : L*p.2=n.2)
    (t0 : D*t.1=w.1) (t1 : D*t.2.1=w.2.1) (t2 : D*t.2.2=w.2.2)
    (h0 : a.2*b.1-a.1*b.2=2*D*w.1)
    (h1 : ((a.1-b.1)*n.1+(a.2-b.2)*n.2)*(a.1+b.1)=2*D*L*w.2.1)
    (h2 : ((a.1-b.1)*n.1+(a.2-b.2)*n.2)*(a.2+b.2)=2*D*L*w.2.2) : change u v p=t := by
  have dd : D*D≠0 := Rat.ne_of_gt (Rat.mul_pos d d)
  have ddL : D*D*L≠0 := Rat.ne_of_gt (Rat.mul_pos (Rat.mul_pos d d) l)
  have c2 : (2:Rat)*(2:Rat)⁻¹=1 := by decide +kernel
  rw [←u1,←u2,←v1,←v2,←t0] at h0
  rw [←u1,←u2,←v1,←v2,←px,←py,←t1] at h1
  rw [←u1,←u2,←v1,←v2,←px,←py,←t2] at h2
  rw [change_formula]
  apply Prod.ext
  · apply cancel_scaled _ _ _ dd
    simp only [Rat.div_def]; grind
  · apply Prod.ext <;> apply cancel_scaled _ _ _ ddL <;> simp only [scale2,dot2,sub2,add2,Rat.div_def] <;> grind
def pairRep (x : Q2) (a : Zi) : Prop :=
  (scaleI : Rat)*x.1=(a.1 : Rat) ∧ (scaleI : Rat)*x.2=(a.2 : Rat)
def tripleRep (x : Rat × Q2) (a : T3) : Prop :=
  (scaleI : Rat)*x.1=(a.1 : Rat) ∧ pairRep x.2 a.2

private theorem grad_rep (j f k : Nat) : pairRep (slope j f k) (grad (affineCodes (1797*j+f)).1 k) := by
  simp only [pairRep,affineCodes_eq,grad,slope,scalar_eq,and_self]

private theorem three_rep (tab : Array Nat) (v k : Nat) : tripleRep (getTriple tab v k) (three tab v k) := by
  simp only [tripleRep,pairRep,getTriple,three,scalar_eq,and_self]

private theorem pot_rep (j f k : Nat) :
    tripleRep (potential j f k) (three pots (affineCodes (1797*j+f)).2 k) := by
  rw [affineCodes_eq]
  exact three_rep _ _ _

private theorem sum_rep {u v : Rat × Q2} {a b : T3} (h : tripleRep u a) (k : tripleRep v b) :
    tripleRep (addTriple u v) (add a b) := by
  obtain ⟨h₁,h₂,h₃⟩ := h; obtain ⟨k₁,k₂,k₃⟩ := k
  simp only [tripleRep,pairRep,addTriple,add,add2,Rat.intCast_add]
  grind

private theorem neg_rep {u : Rat × Q2} {a : T3} (h : tripleRep u a) : tripleRep (negTriple u) (neg a) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  simp only [tripleRep,pairRep,negTriple,neg,scale2,Rat.intCast_neg]
  grind

private theorem sub_rep {u v : Rat × Q2} {a b : T3} (h : tripleRep u a) (k : tripleRep v b) :
    tripleRep (subTriple u v) (add a (neg b)) := by
  obtain ⟨h₁,h₂,h₃⟩ := h; obtain ⟨k₁,k₂,k₃⟩ := k
  simp only [tripleRep,pairRep,subTriple,add,neg,sub2,Rat.intCast_add,Rat.intCast_neg]
  grind

private theorem res_rep (s t k : Nat) :
    tripleRep (correction s t k) (residue (direction s t) (direction t s) k) := by
  simp only [direction_eq,correction,residue]
  cases h : positiveIndex s t with
  | some i => exact three_rep _ _ _
  | none =>
    cases hb : positiveIndex t s with
    | some i => exact neg_rep (three_rep _ _ _)
    | none => simp [tripleRep,pairRep,tripleZero]

private theorem l_rep : (pointScale : Rat)=latticeDen := by
  simp only [pointScale,latticeDen,Rat.intCast_mul,Rat.intCast_natCast]
private theorem d_pos : 0<(scaleI : Rat) := by decide +kernel
private theorem l_pos : 0<latticeDen := by decide +kernel

private theorem shift_sound {U V : Q2} {u v p : Zi} {T : Rat × Q2} {w : T3}
    (hu : pairRep U u) (hv : pairRep V v) (ht : tripleRep T w) (h : shiftAt u v p w=true) :
    change U V (scaledPoint latticeDen p)=T := by
  obtain ⟨h₀,h₁,h₂⟩ := _root_.of_decide_eq_true h
  have castEq {a b : Int} (t : a=b) : (a : Rat)=(b : Rat) := congrArg (fun i : Int => (i : Rat)) t
  have hA := castEq h₀; have hB := castEq h₁; have hC := castEq h₂
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,l_rep] at hA hB hC
  have point (t : Int) : latticeDen*((t : Rat)/latticeDen)=(t : Rat) := by
    have hx := Rat.mul_inv_cancel latticeDen (Rat.ne_of_gt l_pos)
    simp only [Rat.div_def]; grind
  exact change_coordinates (scaleI : Rat) latticeDen d_pos l_pos U V _ T
    ((u.1 : Rat),(u.2 : Rat)) ((v.1 : Rat),(v.2 : Rat)) ((p.1 : Rat),(p.2 : Rat))
    ((w.1 : Rat),(w.2.1 : Rat),(w.2.2 : Rat)) hu.1 hu.2 hv.1 hv.2 (point _) (point _)
    ht.1 ht.2.1 ht.2.2 hA hB hC

private theorem no_shift (x p : Q2) : change x x p=tripleZero := by
  rw [change_formula]
  simp only [tripleZero,sub2,dot2,scale2,Rat.sub_self,Rat.zero_mul,Rat.add_zero,Rat.div_def]
  apply Prod.ext <;> simp only <;> grind

private theorem regular (j f g a b : Nat) (h : affineCodes (1797*j+f)=affineCodes (1797*j+g))
    (o : direction (1797*j+f) (1797*j+g)=none) (n : direction (1797*j+g) (1797*j+f)=none) :
    localCheck j f j g a b=true := by
  rw [direction_eq] at o n
  rw [affineCodes_eq,affineCodes_eq,Prod.mk.injEq] at h
  simp only [localCheck,o,n,Option.isNone_none,Bool.true_or,and_self,decide_true,Bool.true_and]
  apply List.all_eq_true.mpr
  intro k _
  have su : slope j f k=slope j g k := by unfold slope; rw [h.1]
  have pu : potential j f k=potential j g k := by unfold potential; rw [h.2]
  simp [su,pu,o,n,correction,no_shift,tripleZero,subTriple,addTriple,sub2,add2,Rat.sub_self,Rat.add_zero]

theorem local_sound (j f l g a b : Nat) (h : integerLocal j f l g a b=true) :
    localCheck j f l g a b=true := by
  let s := 1797*j+f
  let t := 1797*l+g
  let u := affineCodes s
  let v := affineCodes t
  let o := direction s t
  let n := direction t s
  by_cases flat : j=l ∧ u=v ∧ o=none ∧ n=none
  · obtain ⟨rfl,same,ho,hn⟩ := flat
    exact regular j f g a b same ho hn
  · simp only [integerLocal] at h
    rw [if_neg flat] at h
    obtain ⟨⟨single,coords⟩,all⟩ := (Bool.and_eq_true_iff.mp h).imp (fun h => Bool.and_eq_true_iff.mp h) id
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply Bool.and_eq_true_iff.mpr
      refine ⟨?_,?_⟩
      · simpa only [direction_eq] using single
      · apply _root_.decide_eq_true
        rcases Bool.or_eq_true_iff.mp coords with hj|hc
        · obtain rfl := beq_iff_eq.mp hj
          exact ⟨rfl,rfl⟩
        · obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
          exact ⟨congrArg (scaledPoint latticeDen) (beq_iff_eq.mp ha),
            congrArg (scaledPoint latticeDen) (beq_iff_eq.mp hb)⟩
    · apply List.all_eq_true.mpr
      intro k hk
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all k hk)
      have field := sum_rep (sub_rep (pot_rep l g k) (pot_rep j f k)) (res_rep s t k)
      exact _root_.decide_eq_true ⟨shift_sound (grad_rep j f k) (grad_rep l g k) field ha,
        shift_sound (grad_rep j f k) (grad_rep l g k) field hb⟩

theorem edge_sound (x j : Nat) (hx : x<2697) (h : integerEdge x j=true) : placedEdge x j=true := by
  simp only [placedEdge,←indexedEdge_eq x hx,←indexedFaces_eq x hx]
  unfold integerEdge at h
  by_cases port : isPortB (indexedEdge x)=true
  · rw [if_pos port]
  · rw [if_neg port] at h ⊢
    by_cases upper : (indexedFaces x).1<561 ∧ (indexedFaces x).2<561
    · rw [if_pos upper] at h ⊢
      by_cases top : j=6
      · rw [if_pos top] at h ⊢; exact local_sound _ _ _ _ _ _ h
      · rw [if_neg top]
    · rw [if_neg upper] at h ⊢
      by_cases lower : 561≤(indexedFaces x).1 ∧ 561≤(indexedFaces x).2
      · rw [if_pos lower] at h ⊢
        by_cases low : j<6
        · rw [if_pos low] at h ⊢; exact local_sound _ _ _ _ _ _ h
        · rw [if_neg low]
      · rw [if_neg lower] at h ⊢
        by_cases rim : indexedEdge x=rimEdge j ∧ j<6
        · rw [if_pos rim] at h ⊢; exact local_sound _ _ _ _ _ _ h
        · rw [if_neg rim]

#print axioms edge_sound
end ConvexUnfolding.SectionK.ReliefPackets.Winding.HingeIntegral
