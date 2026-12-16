module
public import ConvexUnfolding.Nets.Tables.ReliefBaseMatrices
public import ConvexUnfolding.Nets.Tables.ReliefBaseHeights
public import ConvexUnfolding.Nets.Tables.ReliefPacketRootGrid
public import ConvexUnfolding.Nets.Tables.ReliefPacketStrain
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasPlacement

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The gradient bound before the six optional lower reflections

A face either uses three unchanged preliminary heights or inherits the
single gradient of one of the two active seed triangles.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorAtlas ConvexUnfolding.SectionK.ExteriorGrid

theorem rawPoint_fp (v : Nat) (hv : v<901) : rawPoint v=fpPt v := by
  change scaledPoint footprintDen (fpLook v)=_
  rw [fpLook_eq v (by have := vtab_length_ge; omega)]
  unfold scaledPoint fpPt
  rw [literal_den]

theorem base_column_bounds (q : Nat) (hq : q<1799) :
    let col := invCols (baseMatrixFace q)
    VectorBox (templateDetDen:Rat) (2^168) col.1 ∧ VectorBox (templateDetDen:Rat) (2^168) col.2 := by
  have hc := matrix_checked q hq
  simp only [baseMatrixCheck,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨⟨scalarBox_of_den hc.1.1 hc.1.2,scalarBox_of_den hc.2.1.1 hc.2.1.2⟩,
    scalarBox_of_den hc.2.2.1.1 hc.2.2.1.2,scalarBox_of_den hc.2.2.2.1 hc.2.2.2.2⟩

theorem gradient_from_columns (H : Nat → Rat) (f : Nat × Nat × Nat) :
    gradient rawPoint H f=add2 (scale2 (H f.2.1-H f.1) (invCols f).1)
      (scale2 (H f.2.2-H f.1) (invCols f).2) := by
  apply Prod.ext <;> simp only [gradient,invCols,baseTriGrad,det2,sub2,scale2,add2,Rat.div_def] <;> grind

theorem base_gradient_bound (D : Nat) (H : Nat → Rat) (q : Nat) (hq : q<1799)
    (h : ∀ k : Fin 3, ScalarBox (D:Rat) 2 (H (Labels.labelAt (baseMatrixFace q) k))) :
    VectorBox ((D:Rat)*templateDetDen) (2^171) (gradient rawPoint H (baseMatrixFace q)) := by
  obtain ⟨h0,h1⟩ := base_column_bounds q hq
  have hv := vector_add (vector_scale ((h 1).sub (h 0)) h0) (vector_scale ((h 2).sub (h 0)) h1)
  rw [gradient_from_columns]
  exact ⟨hv.1.mono (by decide +kernel),hv.2.mono (by decide +kernel)⟩

private theorem same_input (H : Nat → Rat) (N : Nat) (f : Nat × Nat × Nat)
    (h : ∀ k : Fin 3, Labels.labelAt f k<285) :
    gradient rawPoint (fun w => H (sh N w)) f=gradient rawPoint H f := by
  have e0 : sh N f.1=f.1 := sh_small (h 0)
  have e1 : sh N f.2.1=f.2.1 := sh_small (h 1)
  have e2 : sh N f.2.2=f.2.2 := sh_small (h 2)
  simp only [gradient,e0,e1,e2]

private theorem seed_profile (j : Nat) (h : j=0 ∨ j=68) :
    let f := parTri j
    f=baseMatrixFace (if j=0 then 1797 else 1798) ∧
      allInM f (regM.getD j 0)=true ∧
      ∀ k : Fin 3, oldLabel (Labels.labelAt f k)=true ∧ Labels.labelAt f k<285 := by
  rcases h with rfl|rfl <;> decide +kernel

theorem template_gradient_bound (D : Nat) (H : Nat → Rat) (N : Nat)
    (hh : ∀ v, v<901 → oldLabel v=true → ScalarBox (D:Rat) 2 (H (sh N v)))
    (q : Nat) (hq : q<1797) :
    VectorBox ((D:Rat)*templateDetDen) (2^171)
      (gradient rawPoint (fun w => heightsAt H reliefZero (sh N w)) (F0 q)) := by
  let f := F0 q
  let K := heightsAt H reliefZero
  have hqf : baseMatrixFace q=f := by simp only [baseMatrixFace,show q≠1797 by omega,show q≠1798 by omega,ite_false,f]
  have hh' (v : Nat) (hv : v<901) (ho : oldLabel v=true) : ScalarBox (D:Rat) 2 (K (sh N v)) := by
    have hb : oldLabel (sh N v)=true := by
      unfold oldLabel at ho ⊢
      simp only [decide_eq_true_eq] at ho ⊢
      unfold sh SectionC.FixedGuardConstruction.sourceShift
      split <;> omega
    rw [show K (sh N v)=H (sh N v) by exact heightsAt_outside H reliefZero _ (not_born _ hb)]
    exact hh v hv ho
  have hsmall (k : Fin 3) : Labels.labelAt f k<901 := by
    have hf := faceOK_at q hq
    change Ext.faceOK q f=true at hf
    unfold Ext.faceOK at hf
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hf
    rcases Fib.CP.fin3 k with rfl|rfl|rfl
    · exact hf.1.1.1
    · exact hf.1.1.2
    · exact hf.1.2
  have old (hf : ∀ k : Fin 3, oldLabel (Labels.labelAt f k)=true) :
      VectorBox ((D:Rat)*templateDetDen) (2^171) (gradient rawPoint (fun w => K (sh N w)) f) := by
    have h := base_gradient_bound D (fun w => K (sh N w)) q (by omega)
    rw [hqf] at h
    exact h (fun k => hh' _ (hsmall k) (hf k))
  by_cases hup : q<561
  · have hnd : Nondeg rawPoint f := by
      have hc := faceOK_at q hq
      change Ext.faceOK q f=true at hc
      simp only [Ext.faceOK,Bool.and_eq_true,hup,ite_true,decide_eq_true_eq] at hc
      unfold Nondeg
      rw [rawPoint_fp f.1 hc.1.1.1,rawPoint_fp f.2.1 hc.1.1.2,rawPoint_fp f.2.2 hc.1.2]
      exact Rat.ne_of_gt (fpPt_det_pos _ _ _ hc.1.1.1 hc.1.1.2 hc.1.2 hc.2)
    have seed (j : Nat) (hj : j=0 ∨ j=68) (hin : allInM f (regM.getD j 0)=true) :
        VectorBox ((D:Rat)*templateDetDen) (2^171) (gradient rawPoint (fun w => K (sh N w)) f) := by
      have hj' : j<136 := by omega
      let s := parTri j
      have hs := seed_profile j hj
      have hfp (v : Nat) (hv : v<285) := rawPoint_fp v (by omega)
      obtain ⟨c,g,ha⟩ := regionM_affine rawPoint hfp H reliefZero j hj' (fun _ _ => rfl)
      have hgrad (z : Nat × Nat × Nat) (hn : Nondeg rawPoint z) (h : allInM z (regM.getD j 0)=true) :
          gradient rawPoint K z=g := gradient_affine rawPoint K z hn c g
        (ha _ (allInM_spec z _ h _ (Or.inl rfl))) (ha _ (allInM_spec z _ h _ (Or.inr (Or.inl rfl))))
        (ha _ (allInM_spec z _ h _ (Or.inr (Or.inr rfl))))
      have hr := (region_at j hj').1
      simp only [regionOK,Bool.and_eq_true] at hr
      have hsnd : Nondeg rawPoint s := nondeg_of_triNd rawPoint hfp s (hs.2.2 0).2 (hs.2.2 1).2
        (hs.2.2 2).2 hr.1.1.1
      rw [same_input K N f (upper_small q hup),hgrad f hnd hin,←hgrad s hsnd hs.2.1,←same_input K N s (fun k => (hs.2.2 k).2)]
      have hbs := base_gradient_bound D (fun w => K (sh N w)) (if j=0 then 1797 else 1798)
        (by split <;> decide)
      rw [←hs.1] at hbs
      exact hbs (fun k => hh' _ (by have := (hs.2.2 k).2; omega) (hs.2.2 k).1)
    rcases base_regions_face f (upper_in_literal q hup) with ho|h0|h68
    · apply old
      intro k
      rcases Fib.CP.fin3 k with rfl|rfl|rfl
      · exact ho.1
      · exact ho.2.1
      · exact ho.2.2
    · exact seed 0 (Or.inl rfl) h0
    · exact seed 68 (Or.inr rfl) h68
  · apply old
    intro k
    have hlow := RootMass.lower_face_labels q (by omega) hq
    simp only [RootMass.lowerFaceCheck,RootMass.lowerPoint,Bool.and_eq_true,decide_eq_true_eq] at hlow
    have old_of_lower (w : Nat) (hw : 3≤w ∧ w<9 ∨ 285≤w) : oldLabel w=true := by
      unfold oldLabel
      apply decide_eq_true
      omega
    rcases Fib.CP.fin3 k with rfl|rfl|rfl
    · exact old_of_lower _ hlow.1.1
    · exact old_of_lower _ hlow.1.2
    · exact old_of_lower _ hlow.2

#print axioms template_gradient_bound
end ConvexUnfolding.SectionK.ReliefPackets
