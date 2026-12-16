module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSlopeBounds
public import ConvexUnfolding.Nets.Tables.ReliefCoarseChart
public import ConvexUnfolding.Nets.Tables.ReliefCoarseBaselineStars
public import ConvexUnfolding.Nets.Heights.WordPrograms

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Coarse and actual slopes on an arbitrary decoded exterior chart
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Interface (W srcT srcN)
open ConvexUnfolding.SectionI.ReliefSelection
open ConvexUnfolding.SectionC.CircuitBounds ConvexUnfolding.SectionC.DyadicBounds
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionD.BinarySourceAssembly (Output)

set_option maxRecDepth 16000

theorem selected_cap (P : Nat → Q2) (N T : Nat) (hT : 1≤T) (e : W)
    (hP : FootprintAt P N) (hd : decode N e=true) (q : Nat) (hq : q<1797) :
    Box (capG P (templateLift N (selectedCoarse T)) N (layoutOf P N e) q) (7/2) := by
  let G := fun K => capG P (templateLift N K) N (layoutOf P N e) q
  have h0 := lift_cap P N e hP hd coarseRaw 2 (by decide) q hq (raw_coarse_slopes q hq).1
  have hx (i : Fin 3) := lift_cap P N e hP hd (rawHat i) (2^144) (by decide +kernel) q hq (raw_hat_slope i q hq)
  have hb (i : Fin 3) : Bounded (baselineRelief i T) (radius 350) := by
    have hpos := (baseline_assertion i T hT).1
    have hu := (baseline_box i T hT).2
    change baselineRelief i T*power 350<1/2 at hu
    have ident : radius 350*power 350=1 := Rat.div_mul_cancel (power_ne_zero 350)
    refine ⟨by have := radius_pos 350; grind,?_⟩
    apply Classical.byContradiction
    intro hn
    have hh : radius 350≤baselineRelief i T := by grind
    have he := Rat.mul_le_mul_of_nonneg_right hh (power_nonneg 350)
    grind
  have hz (i : Fin 3) := box_scale _ _ _ _ (hb i) (hx i)
  have he : G (selectedCoarse T)=add2 (add2 (add2 (G coarseRaw) (scale2 (baselineRelief 0 T) (G (rawHat 0))))
      (scale2 (baselineRelief 1 T) (G (rawHat 1)))) (scale2 (baselineRelief 2 T) (G (rawHat 2))) := by
    have add (H K : Nat → Rat) (z : Rat) : G (fun w => H w+z*K w)=add2 (G H) (scale2 z (G K)) :=
      cap_add_scaled P (templateLift N H) (templateLift N K) N e q z
    let A := fun w => coarseRaw w+baselineRelief 0 T*rawHat 0 w
    let B := fun w => A w+baselineRelief 1 T*rawHat 1 w
    exact (add B (rawHat 2) _).trans (by rw [show G B=_ from add A (rawHat 1) _,show G A=_ from add coarseRaw (rawHat 0) _])
  rw [show capG P (templateLift N (selectedCoarse T)) N (layoutOf P N e) q=G (selectedCoarse T) from rfl,he]
  apply box_mono _ _ _ (box_add _ _ _ _ (box_add _ _ _ _ (box_add _ _ _ _ h0 (hz 0)) (hz 1)) (hz 2))
  decide +kernel

theorem actual_coarse_caps (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (o : Output) (ho : Con.preliminary x=some o) (e : W) (hd : decode (srcN x) e=true)
    (q : Nat) (hq : q<1797) :
    let G := fun H => capG (refP o) H (srcN x) (layoutOf (refP o) (srcN x) e) q
    let A := G (heightsAt (refH o) reliefZero)
    let C := G (templateLift (srcN x) (selectedCoarse (srcT x)))
    let τ := 1/(srcT x:Rat)
    Magn 4 A ∧ Magn 4 C ∧ Magn (radius 764*τ) (sub2 A C) := by
  intro G A C τ
  let N := srcN x
  let P := refP o
  let K := templateLift N (selectedCoarse (srcT x))
  let D := templateLift N tinyRaw
  have hP := footprintVtab x src hx o ho
  have hT := Programs.srcT_pos hx
  have ht : (1:Rat)≤(srcT x:Rat) := by exact_mod_cast hT
  have ht0 : 0<τ := inverse_positive _ (by grind)
  have ht1 : τ≤1 := by
    have h := (positive_inverse_bound (srcT x:Rat) 1 (by decide) ht).2
    change 1/(srcT x:Rat)≤1
    rwa [show (1:Rat)/1=1 by decide +kernel] at h
  have equal : A=add2 C (scale2 τ (G D)) := by
    have hg : A=G (fun w => K w+τ*D w) := by
      apply gradient_eq_of_corners
      intro k
      change nominalHeight P (heightsAt (refH o) reliefZero) N e q k=
        nominalHeight P (fun w => K w+τ*D w) N e q k
      rw [nominal_height_template _ _ _ _ _ hq,nominal_height_template _ _ _ _ _ hq]
      let w := Labels.labelAt (F0 q) k
      have hsmall := (fixed_face_support q hq w (labelAt_mem _ _)).1
      change heightsAt (refH o) reliefZero (sh N w)=templateLift N _ (sh N w)+τ*templateLift N _ (sh N w)
      rw [templateLift_shift,templateLift_shift]
      exact base_height_template x src hx o ho w hsmall
    exact hg.trans (cap_add_scaled P K D N e q τ)
  have hc := selected_cap P N (srcT x) hT e hP hd q hq
  have hdBox := lift_cap P N e hP hd tinyRaw (8/(2:Rat)^768) (by decide +kernel) q hq (raw_coarse_slopes q hq).2
  have hd0 := box_scale τ _ τ _ (show Bounded τ τ from ⟨by grind,Rat.le_refl⟩) hdBox
  have hdx : Box (scale2 τ (G D)) (radius 764*τ) := by
    apply box_mono _ _ _ hd0
    have he := Rat.mul_le_mul_of_nonneg_right
      (show (8/(2:Rat)^768)*(3/2)≤radius 764 by decide +kernel) (Rat.le_of_lt ht0)
    grind
  have hh := box_add _ _ _ _ hc hdx
  have he4 : 7/2+radius 764*τ≤4 := by
    have he := Rat.mul_le_mul_of_nonneg_left ht1 (Rat.le_of_lt (radius_pos 764))
    have hsmall : radius 764≤1/2 := by decide +kernel
    grind
  have asMagn (v : Q2) (s : Rat) (h : Box v s) : Magn s v := ⟨zeroGrid h.1,zeroGrid h.2⟩
  refine ⟨asMagn _ _ (equal ▸ box_mono _ _ _ hh he4),asMagn _ _ (box_mono _ _ _ hc (by decide +kernel)),?_⟩
  have sub : sub2 A C=scale2 τ (G D) := by rw [equal]; simp only [add2,sub2]; apply Prod.ext <;> dsimp only <;> grind
  rw [sub]
  exact asMagn _ _ hdx

#print axioms actual_coarse_caps
end ConvexUnfolding.SectionK.ReliefPackets
