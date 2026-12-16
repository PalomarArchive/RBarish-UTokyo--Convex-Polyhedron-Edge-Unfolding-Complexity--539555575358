module
public import ConvexUnfolding.Nets.Tables.ReliefTinyCorrection
public import ConvexUnfolding.Nets.Tables.ReliefPacketPolarization
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineCaps

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact cancellation of the tiny profile's linear term on every emitted row
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Tiny
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W)
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

set_option maxRecDepth 12000

def adjusted (s : Rat) (a b c d cor : Q2) := sub2 (sub2 (sub2 a b) (scale2 s (sub2 c d))) cor

private theorem adjusted_strain (s : Rat) (p a b c d a' b' c' d' t t' : Q2) :
    dot2 p (sub2 (adjusted s a' b' c' d' t') (adjusted s a b c d t))=
    dot2 p (sub2 a' a)-dot2 p (sub2 b' b)-s*(dot2 p (sub2 c' c)-dot2 p (sub2 d' d))-dot2 p (sub2 t' t) := by
  simp only [adjusted,dot2,sub2,scale2]; grind

private theorem adjusted_row (s : Rat) (p a b c d a' b' c' d' t : Q2)
    (h1 : adjusted s a b c d t=(0,0)) (h2 : adjusted s a' b' c' d' t=(0,0)) :
    det2 p (sub2 a' a)=det2 p (sub2 b' b)+s*(det2 p (sub2 c' c)-det2 p (sub2 d' d)) := by
  have h1x := congrArg Prod.fst h1; have h1y := congrArg Prod.snd h1
  have h2x := congrArg Prod.fst h2; have h2y := congrArg Prod.snd h2
  simp only [adjusted,det2,sub2,scale2] at h1x h1y h2x h2y ⊢
  grind

theorem tiny_row_expansion_of (P : Nat → Q2) (N : Nat) (hN : 0<N) (e : W) (hP : FootprintAt P N)
    (hd : decode N e=true) (nu : Rat) (O : Q2) (b : Nat → Rat) (z : Rat)
    (A : Nat → Rat) (hAeq : ∀ q, q<1797 → ∀ k : Fin 3,
      nominalHeight P A N e q k=nominalHeight P (templateLift N (coarseModel b)) N e q k+
        z*nominalHeight P (templateLift N tinyRaw) N e q k)
    (f g : Nat) (r : Row) (hr : IsRow P N e f g r) :
    let B := templateLift N (coarseModel b)
    let K := templateLift N tinyRaw
    let R := fun H => rowValue P H nu O N e f g r
    R A=R B+z*z*(R K-R (fun _ => 0)) := by
  intro B K R
  let Z := fun _ : Nat => (0:Rat)
  let U := fun H => nominalCorners P H nu O N e
  let H := fun J => nominalHeight P J N e
  let C := cornerProduct P N e b z
  let V := fun q k => adjusted (z*z) (U A q k) (U B q k) (U K q k) (U Z q k) (C q k)
  have hz (q : Nat) (k : Fin 3) : H Z q k=0 := rfl
  have ha (q : Nat) (hq : q<1797) (k : Fin 3) : H A q k=H B q k+z*H K q k := hAeq q hq k
  have strain (q : Nat) (hq : q<1797) (i j : Fin 3) :
      dot (sub (corner (nominalLayout P N e q) j) (corner (nominalLayout P N e q) i)) (sub (V q j) (V q i))=0 := by
    let p := sub2 (corner (nominalLayout P N e q) j) (corner (nominalLayout P N e q) i)
    let Gr := capG P B N (layoutOf P N e) q
    let d := fun J => H J q j-H J q i
    have S (J : Nat → Rat) : 2*dot2 p (sub2 (U J q j) (U J q i))=d J*d J := by
      have hn := nominalCorners_strain P J nu O N e hP hd q hq i j
      simpa only [p,d,U,H,dot,sub,dot2,sub2,Rat.zero_mul,Rat.add_zero] using hn
    have hgrad : dot2 Gr p=d B := by
      unfold p; rw [nominalLayout_corner,nominalLayout_corner]
      exact HGT.gradient_dot_corners _ _ _ (layout_det_ne P N e hP hd q hq) _ _ i.isLt j.isLt
    have hprod : dot2 p (sub2 (C q j) (C q i))=z*d B*d K := by
      change dot2 p (sub2 (scale2 (z*H K q j) Gr) (scale2 (z*H K q i) Gr))=_
      rw [←hgrad]
      simp only [dot2,sub2,scale2,d]
      grind
    change dot2 p (sub2 (V q j) (V q i))=0
    simp only [V,adjusted_strain,hprod]
    have e0 : d Z=0 := by simp only [d,hz,Rat.sub_self]
    have e1 : d A=d B+z*d K := by simp only [d,ha q hq]; grind
    have hA := S A; have hB := S B; have hK := S K; have hZ := S Z
    rw [e1] at hA; rw [e0] at hZ
    grind
  have glued : SelectedCornerGlued P N e V := by
    intro h hm i j he hh
    have huu (J : Nat → Rat) := nominal_glued P J N hN e hP hd nu O h hm i j he hh
    obtain ⟨hf,hg⟩ := selectedHinges_faces N e _ h hm
    have equalpos : tableCorner P N e h.1 i=tableCorner P N e h.2.1 j := by
      rw [←nominal_corner_table,←nominal_corner_table,nominalLayout_corner,nominalLayout_corner,he]
    have hcor := product_at_common P N e hP hd b z _ _ hf hg i j equalpos
    simp only [V,U,C,huu A,huu B,huu K,huu Z,hcor]
  have zeroPort (j : Nat) (hj : j<3) (k : Fin 3) : H K (bridgeFace j) k=0 := by
    rw [show H K (bridgeFace j) k=K (sh N (Labels.labelAt (F0 (bridgeFace j)) k)) from
      nominal_height_template _ _ _ _ _ (Nat.lt_trans (port_faces_upper j hj) (by decide)) _]
    change templateLift N _ (sh N _)=0
    rw [templateLift_shift]
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases Fib.CP.fin3 k with rfl|rfl|rfl <;> decide +kernel
  have root (j : Nat) (hj : j<3) (k : Fin 3) : V (bridgeFace j) k=(0,0) := by
    have hA := bridge_value_congr P A B N hN e hd nu O j hj (fun i => by
      change H A (bridgeFace j) i=H B (bridgeFace j) i
      rw [ha (bridgeFace j) (Nat.lt_trans (port_faces_upper j hj) (by decide)) i,zeroPort j hj i,Rat.mul_zero,Rat.add_zero]) k
    have hK := bridge_value_congr P K Z N hN e hd nu O j hj (zeroPort j hj) k
    have hC : C (bridgeFace j) k=(0,0) := by
      change scale2 (z*H K _ _) _=_
      rw [zeroPort j hj k,Rat.mul_zero]
      simp only [scale2,Rat.zero_mul]
    simp only [V,U,adjusted,hA,hK,hC,sub2,scale2,Rat.sub_self,Rat.mul_zero]
  have values := zero_on_decoded_forest P N hN e hP hd V strain glued root
  obtain ⟨hf,hg,ha,hb,hcommon,_⟩ := isRow_geometry P N e hP f g r hr
  let i : Fin 3 := ⟨r.1,ha⟩
  let j : Fin 3 := ⟨r.2.1,hb⟩
  have same : tableCorner P N e f i=tableCorner P N e g j := by
    rw [←nominal_corner_table,←nominal_corner_table,located_corner,located_corner]; exact hcommon
  have hc := product_at_common P N e hP hd b z f g hf hg i j same
  have h1 := values f hf i
  have h2 := values g hg j
  change C f i=C g j at hc
  simp only [V,hc] at h1 h2
  exact adjusted_row (z*z) r.2.2 _ _ _ _ _ _ _ _ _ h1 h2

open ConvexUnfolding.SectionI.CanB
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)
open ConvexUnfolding.SectionI.Interface (srcN srcT)
open ConvexUnfolding.SectionI.ReliefSelection

theorem tiny_row_expansion (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (P : Nat → Q2) (e : W) (hN : 0<srcN x)
    (hP : FootprintAt P (srcN x)) (hd : decode (srcN x) e=true) (nu : Rat) (O : Q2)
    (f g : Nat) (r : Row) (hr : IsRow P (srcN x) e f g r) :
    let T := srcT x
    let N := srcN x
    let R := fun H => rowValue P H nu O N e f g r
    R (heightsAt (refH o) reliefZero)=R (templateLift N (selectedCoarse T))+
      (1/(T:Rat))*(1/(T:Rat))*(R (templateLift N tinyRaw)-R (fun _ => 0)) := by
  intro T N R
  apply tiny_row_expansion_of P N hN e hP hd nu O _ _ _ ?_ f g r hr
  intro q hq k
  rw [nominal_height_template _ _ _ _ _ hq,nominal_height_template _ _ _ _ _ hq,
    nominal_height_template _ _ _ _ _ hq,templateLift_shift,templateLift_shift]
  let w := Labels.labelAt (F0 q) k
  exact base_height_template x src hx o ho w (fixed_face_support q hq w (labelAt_mem _ _)).1

#print axioms tiny_row_expansion
end ConvexUnfolding.SectionK.ReliefPackets.Tiny
