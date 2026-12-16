module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineStars
public import ConvexUnfolding.Nets.Tables.ReliefPacketPolarization

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The exact quadratic response of the three baseline hats

On a baseline star the raw coarse slope is constant. Its mixed strain
has the same displacement on coincident copies of the marked vertex.
Propagation on the decoded forest therefore leaves only the squared hat
coefficient in each optional row.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

private def corrected (s z h : Rat) (v a b c d : Q2) := sub2 (sub2 (sub2 a b) (scale2 s (sub2 c d))) (scale2 (z*h) v)

private theorem corrected_strain (s z h k : Rat) (v p a b c d a' b' c' d' : Q2) :
    dot2 p (sub2 (corrected s z k v a' b' c' d') (corrected s z h v a b c d))=
      dot2 p (sub2 a' a)-dot2 p (sub2 b' b)-s*(dot2 p (sub2 c' c)-dot2 p (sub2 d' d))-
      z*dot2 p (sub2 (scale2 k v) (scale2 h v)) := by
  simp only [corrected,dot2,sub2,scale2]
  grind

private theorem corrected_row (s z h : Rat) (v p a b c d a' b' c' d' : Q2)
    (ha : corrected s z h v a b c d=(0,0)) (hb : corrected s z h v a' b' c' d'=(0,0)) :
    det2 p (sub2 a' a)=det2 p (sub2 b' b)+s*(det2 p (sub2 c' c)-det2 p (sub2 d' d)) := by
  have hx := congrArg Prod.fst ha
  have hy := congrArg Prod.snd ha
  have kx := congrArg Prod.fst hb
  have ky := congrArg Prod.snd hb
  simp only [corrected,sub2,scale2,det2] at hx hy kx ky ⊢
  grind

theorem hat_row_step (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (i : Fin 3) (coeff : Nat → Rat) (z : Rat) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    let K := templateLift N (rawHat i)
    let B := templateLift N (beforeHat i coeff)
    let R := fun H => rowValue P H nu O N e f g r
    R (fun w => B w+z*K w)=R B+z*z*(R K-R (fun _ => 0)) := by
  intro K B R
  let A := fun w => B w+z*K w
  let Z := fun _ : Nat => (0:Rat)
  let U := fun H => nominalCorners P H nu O N e
  let H := fun J => nominalHeight P J N e
  let v := starGradient i
  let V := fun q k => corrected (z*z) z (H K q k) v (U A q k) (U B q k) (U K q k) (U Z q k)
  have hz (q : Nat) (k : Fin 3) : H Z q k=0 := rfl
  have ha (q : Nat) (k : Fin 3) : H A q k=H B q k+z*H K q k := rfl
  have strain (q : Nat) (hq : q<1797) (a b : Fin 3) :
      dot (sub (corner (nominalLayout P N e q) b) (corner (nominalLayout P N e q) a)) (sub (V q b) (V q a))=0 := by
    let p := sub2 (corner (nominalLayout P N e q) b) (corner (nominalLayout P N e q) a)
    let d := fun J => H J q b-H J q a
    have S (J : Nat → Rat) : 2*dot2 p (sub2 (U J q b) (U J q a))=d J*d J := by
      have hn := nominalCorners_strain P J nu O N e hP hd q hq a b
      simpa only [p,d,U,H,dot,sub,dot2,sub2,Rat.zero_mul,Rat.add_zero] using hn
    have hprod := hat_strain P N e hP i coeff q hq a b
    change dot2 p (sub2 (scale2 (H K q b) v) (scale2 (H K q a) v))=d B*d K at hprod
    change dot2 p (sub2 (V q b) (V q a))=0
    simp only [V,corrected_strain,hprod]
    have e0 : d Z=0 := by simp only [d,hz,Rat.sub_self]
    have e1 : d A=d B+z*d K := by simp only [d,ha]; grind
    have s1 := S A
    have s2 := S B
    have s3 := S K
    have s4 := S Z
    rw [e1] at s1
    rw [e0] at s4
    grind
  have glue : SelectedCornerGlued P N e V := by
    intro h hm a b he hab
    have hg (J : Nat → Rat) := nominal_glued P J N hN e hP hd nu O h hm a b he hab
    have hh : H K h.2.1 b=H K h.1 a := congrArg (lH K N (layoutOf P N e)) he.symm
    simp only [V,U,hg A,hg B,hg K,hg Z,hh]
  have zeroPort (j : Nat) (hj : j<3) (k : Fin 3) : H K (bridgeFace j) k=0 := by
    rw [show H K (bridgeFace j) k=K (sh N (Labels.labelAt (F0 (bridgeFace j)) k)) from
      nominal_height_template _ _ _ _ _ (Nat.lt_trans (port_faces_upper j hj) (by decide)) _]
    change templateLift N _ (sh N _)=0
    rw [templateLift_shift]
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases Fib.CP.fin3 i with rfl|rfl|rfl <;> rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> decide +kernel
  have root (j : Nat) (hj : j<3) (k : Fin 3) : V (bridgeFace j) k=(0,0) := by
    have eA := bridge_value_congr P A B N hN e hd nu O j hj (fun a => by
      change H A _ _=H B _ _; rw [ha,zeroPort j hj a,Rat.mul_zero,Rat.add_zero]) k
    have eK := bridge_value_congr P K Z N hN e hd nu O j hj (zeroPort j hj) k
    simp only [V,U,corrected,eA,eK,zeroPort j hj,sub2,scale2,Rat.sub_self,Rat.mul_zero,Rat.zero_mul]
  have values := zero_on_decoded_forest P N hN e hP hd V strain glue root
  obtain ⟨hf,hg,ha,hb,hcommon,_⟩ := isRow_geometry P N e hP f g r hr
  let a : Fin 3 := ⟨r.1,ha⟩
  let b : Fin 3 := ⟨r.2.1,hb⟩
  have same : tableCorner P N e f a=tableCorner P N e g b := by
    rw [←nominal_corner_table,←nominal_corner_table,located_corner,located_corner]
    exact hcommon
  have hK := hat_equal_at_corner P N e hP hd f g hf hg a b same i
  change H K f a=H K g b at hK
  have h1 := values f hf a
  have h2 := values g hg b
  simp only [V,hK] at h1 h2
  exact corrected_row _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2

theorem coarse_row_expansion (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (nu : Rat) (O : Q2)
    (coeff : Nat → Rat) (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    let R := fun F => rowValue P (templateLift N F) nu O N e f g r
    let h := fun i => R (rawHat i)-R (fun _ => 0)
    R (coarseModel coeff)=R coarseRaw+coeff 0*coeff 0*h 0+coeff 1*coeff 1*h 1+coeff 2*coeff 2*h 2 := by
  intro R h
  have step (i : Fin 3) := hat_row_step P N hN e hP hd nu O i coeff (coeff i) f g r hr
  let A := fun w => coarseRaw w+coeff 0*rawHat 0 w
  let B := fun w => A w+coeff 1*rawHat 1 w
  have e0 : beforeHat 0 coeff=coarseRaw := by
    funext w
    change coarseRaw w+0+0=_
    rw [Rat.add_zero,Rat.add_zero]
  have e1 : beforeHat 1 coeff=A := by
    funext w
    change A w+0=_
    rw [Rat.add_zero]
  have e2 : beforeHat 2 coeff=B := rfl
  have s0 : R A=R coarseRaw+coeff 0*coeff 0*h 0 := by
    have hh := step 0
    simp only [e0] at hh
    dsimp only [R,h,A,B,coarseModel,templateLift] at hh ⊢
    exact hh
  have s1 : R B=R A+coeff 1*coeff 1*h 1 := by
    have hh := step 1
    simp only [e1] at hh
    dsimp only [R,h,A,B,coarseModel,templateLift] at hh ⊢
    exact hh
  have s2 : R (coarseModel coeff)=R B+coeff 2*coeff 2*h 2 := by
    have hh := step 2
    simp only [e2] at hh
    dsimp only [R,h,A,B,coarseModel,templateLift] at hh ⊢
    exact hh
  rw [s2,s1,s0]

#print axioms hat_row_step
#print axioms coarse_row_expansion
end ConvexUnfolding.SectionK.ReliefPackets
