module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeActual

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

For a carried separating side, the source walk only needs a lower bound
on its dot product with each source displacement. Its ordinate may have
either sign, and the side need not have a unit horizontal component.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionB.FiniteSchedule ConvexUnfolding.SectionC.SourcePlacement
open ConvexUnfolding.SectionC.SourcePlacementInputs ConvexUnfolding.SectionC.SourceCurvatureMargin
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.DoubletClassification ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.CountingSimplePadding
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
noncomputable section

private theorem packet_projection (N : Nat) (mask ss bs : List Bool) (hlen : bs.length=ss.length)
    (hN : N=3*ss.length) (hmask : BE.SW N mask=srcWord ss bs)
    (i r : Nat) (hi : i<N) (hr : r<2) (P : Nat → Point Rat) (u : Nat → Nat → Point Rat)
    (rest : Nat → Nat → Nat) (q : Point Rat) (d : Rat) (hd : 0≤d)
    (term : ∀ a, a<N → d≤ -(kap P u (DS.lfP N rest) (285+a) (DS.nbS N (285+a))*dot q (sub (P r) (P (285+a)))))
    (hcomp : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), EdgeCompat P u (DS.lfP N rest) (285+j) w)
    (hglue : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), ¬MC.Kmask N mask (285+j) w →
      u (DS.lfP N rest (285+j) w) (285+j)=u (DS.lfP N rest w (285+j)) (285+j) ∧
      u (DS.lfP N rest (285+j) w) w=u (DS.lfP N rest w (285+j)) w) :
    let D := det q (sub (u (DS.lfP N rest r (285+i)) r) (u (DS.lfP N rest (285+i) r) r))
    if bit (BE.SW N mask) (3*i+1+r) then D=0 else d≤D := by
  intro D
  have hr01 : r=0 ∨ r=1 := by omega
  have hri (j : Nat) : r∈DS.nbS N (285+j) := by
    rcases hr01 with rfl|rfl
    · exact (DS.root_mem_nbS N j).1
    · exact (DS.root_mem_nbS N j).2
  cases hc : bit (BE.SW N mask) (3*i+1+r) with
  | true =>
    have hcut : ¬MC.Kmask N mask (285+i) r := by
      rcases hr01 with rfl|rfl
      · exact BE.x0_ok N mask i hi hc
      · exact BE.x1_ok N mask i hi hc
    have he := (hglue i hi r (hri i) hcut).2
    simp only [Bool.true_eq,ite_true,D,he,sub,det]; grind
  | false =>
    obtain ⟨l,shape,hbound⟩ := spoke_boundary N mask ss bs hlen hN hmask i r hi hr hc
    have qsum := packet_holonomy N i r hi hr P u rest l shape (fun z hz w hn hl hs => by
      have hel : ∃ j, j<N ∧ z=285+j := by
        rcases shape with rfl|⟨_,rfl⟩ <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        · exact ⟨i,hi,hz⟩
        · rcases hz with he|he
          · exact ⟨i-1,by omega,he⟩
          · exact ⟨i,hi,he⟩
      obtain ⟨a,ha,rfl⟩ := hel
      exact hglue a ha w hn (hbound _ hz w hn hl hs)) hcomp
    have he := FwdR.lemma611_row_y P u (DS.lfP N rest) (DS.nbS N) l (285+i) r qsum
      (hcomp i hi r (hri i)) q
    change d≤D
    dsimp only [D]
    rw [he]
    unfold qS
    rcases shape with rfl|⟨_,rfl⟩
    · simpa only [lsum,Rat.add_zero] using term i hi
    · simp only [lsum,Rat.add_zero]
      have ha := term i hi
      have hb := term (i-1) (by omega)
      grind

theorem actual_projected_walk (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (U : Nat → Fin 3 → Point Rat) (ord : Nat → Order) (s t : Triangle Rat)
    (r a b : Nat) (hr : r<2) (hab : a≤b) (hb : b≤srcN x) (q : Point Rat) (d : Rat) (hd : 0≤d)
    (hq : ∀ j, j<srcN x → d≤dot q (sub (refP o (285+j)) (refP o r))) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let V := sourceFrameField s t x M ord U
    let u := sourceU N V
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
      (DeterministicTreeChecker.right I) U →
    (∀ f, f≤2*N → ∀ k : Fin 3, Labels.recordLabel x M (Labels.faceInTree x M f) ((ord f).index k)=
      SourceFlat.label N f k) →
    FieldStrain (2*N+1) (SourceFlat.face N (refP o)) (fun f k => refH o (SourceFlat.label N f k)) 0 V →
    (∀ k, a≤k → k<b → bit (BE.SW N M) (3*k+1+r)=true) ∨
      d*halfMass (srcT x)≤rootSign r*det q
        (sub (u (sideFace N r a) r) (u (sideFace N r b) r)) := by
  intro N M I V u hglu hord hstrain
  obtain ⟨ss,hlen,hN,hw⟩ := actual_forward_word x src e σ β hf
  have hroute := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  let P := refP o
  let T := srcT x
  let L := compressionBits (coeffHeight x)
  let rest : Nat → Nat → Nat := fun _ _ => 0
  have hn := Val.srcN_pos x src hf.1
  obtain ⟨_,_,hno,hto,_,ht,_,_⟩ := reference_source_data coeffHeight x src hf.1 o href
  rw [hto] at ht
  have hm : 0<halfMass T := by
    unfold halfMass
    rw [Rat.div_def]
    exact Rat.mul_pos nu_positive (Rat.inv_pos.mpr (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr ht)))
  have hbnd := Rat.mul_nonneg hd (Rat.le_of_lt hm)
  apply walk_rows N r hr q u rest (fun i => bit (BE.SW N M) (3*i+1+r)) (d*halfMass T) hbnd ?_ a b hab hb
  intro i hi
  apply packet_projection N M ss β hlen hN hw i r hi hr P u rest q _ hbnd
  · intro j hj
    have hK := Rat.le_of_lt (reference_source_hkappa coeffHeight x src hf.1 o href V hstrain rest j hj)
    have h0 := Rat.mul_le_mul_of_nonneg_left hK hd
    have h1 := Rat.mul_le_mul_of_nonneg_right (hq j hj) (Rat.le_trans (Rat.le_of_lt hm) hK)
    have flip : dot q (sub (P r) (P (285+j)))= -dot q (sub (P (285+j)) (P r)) := by
      unfold dot sub; grind only
    rw [flip]
    grind only
  · intro j hj w hwb
    obtain ⟨j0,j1,k0,k1,_,_,ha,hd,hc,he⟩ := source_neighbor_corners N rest j hj w hwb
    obtain ⟨hleft,hright⟩ := DS.lfP_src_face N rest j hj w hwb
    have hnd (f : Nat) (h : f≤2*N) : Nondegenerate (SourceFlat.face N P f) := Rat.ne_of_gt
      (SourceFlat.reference_source_positive coeffHeight x src hf.1 o href f h)
    exact CT.edgeCompat_of_strain (2*N+1) (SourceFlat.face N P) (SourceFlat.label N) V P (refH o)
      (DS.lfP N rest) hstrain (fun f _ k => SourceFlat.corner_face N P f k)
      (fun f h => source_labels_distinct N hn f (by omega))
      (285+j) w j0 j1 k0 k1 (by omega) (by omega) ha hd hc he (source_neighbor_sq N P hnd rest j hj w hwb)
  · intro j hj w hwb hk
    exact source_star_field_glue x src hf.1 M hroute U hglu ord hord s t rest j hj w hwb hk

#print axioms actual_projected_walk
end
end ConvexUnfolding.SectionK.SourceSpokes
