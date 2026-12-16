module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeActual
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeFan
public import ConvexUnfolding.Nets.TheoremT.SourceSpokeReserve

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A retained interval has a single developed root, even when the support
is carried by a third face. A broken interval with a projection of at
least one thirty-second pays for two first-order error bounds.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionC.DyadicBounds ConvexUnfolding.SectionC.SourcePlacementInputs
open ConvexUnfolding.SectionC.SourceCurvatureMargin
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase

private def identityTriangle : Triangle Rat := ⟨(0,0),(1,0),(0,1)⟩
private theorem pull_identity (v : Point Rat) : pullVector identityTriangle identityTriangle v=v := by
  have one : linearNormalize identityTriangle identityTriangle (1,0)=(1,0) := by decide +kernel
  have two : linearNormalize identityTriangle identityTriangle (0,1)=(0,1) := by decide +kernel
  unfold pullVector
  rw [one,two]
  apply Prod.ext <;> simp only [dot] <;> grind

theorem source_label_injective {N f : Nat} (hn : 0<N) (hf : f≤2*N) {a b : Fin 3}
    (h : SourceFlat.label N f a=SourceFlat.label N f b) : a=b := by
  obtain ⟨h01,h12,h02⟩ := source_labels_distinct N hn f hf
  rcases CP.fin3 a with rfl|rfl|rfl <;> rcases CP.fin3 b with rfl|rfl|rfl <;> grind only

theorem retained_root_fields (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (U : Nat → Fin 3 → Point Rat) (hgl : let I := Labels.recordInput x mask
      FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I)
        (DeterministicTreeChecker.right I) U)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3, Labels.recordLabel x mask
      (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (r a b : Nat) (hr2 : r<2) (hab : a≤b) (hb : b≤srcN x)
    (ka kb : Fin 3) (ha : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ka=r)
    (hbv : SourceFlat.label (srcN x) (sideFace (srcN x) r b) kb=r)
    (hkeep : ∀ i, a≤i → i<b → bit (BE.SW (srcN x) mask) (3*i+1+r)=true) :
    let J := fun i => sideFace (srcN x) r i
    let faceId := Labels.faceInTree x mask
    U (faceId (J a)) ((ord (J a)).index ka)=
      U (faceId (J b)) ((ord (J b)).index kb) := by
  intro J faceId
  let N := srcN x
  let V := sourceFrameField identityTriangle identityTriangle x mask ord U
  let u := sourceU N V
  let I := Labels.recordInput x mask
  let rest : Nat → Nat → Nat := fun _ _ => 0
  have step (i : Nat) (lo : a≤i) (up : i<b) : u (J i) r=u (J (i+1)) r := by
    have hi : i<N := by omega
    have hk := hkeep i lo up
    have hr01 : r=0 ∨ r=1 := by omega
    have nn : r∈DS.nbS N (285+i) := by rcases hr01 with rfl|rfl <;> first | exact (DS.root_mem_nbS N i).1 | exact (DS.root_mem_nbS N i).2
    have nk : ¬MC.Kmask N mask (285+i) r := by
      rcases hr01 with rfl|rfl
      · exact BE.x0_ok N mask i hi hk
      · exact BE.x1_ok N mask i hi hk
    have same := (source_star_field_glue x src hx mask hr U hgl ord hord identityTriangle identityTriangle rest i hi r nn nk).2
    rcases hr01 with rfl|rfl
    · simpa only [J,sideFace,N,hi,ite_true,Nat.add_zero,DS.sf1 _ _ _ hi,DS.sf3 _ _ _ hi,u,V] using same.symm
    · simpa only [J,sideFace,N,hi,ite_true,DS.sf2 _ _ _ hi,DS.sf4 _ _ _ hi,u,V] using same
  have path (n : Nat) (hn : a+n≤b) : u (J a) r=u (J (a+n)) r := by
    induction n with
    | zero => rfl
    | succ n ih => exact (ih (by omega)).trans (step (a+n) (by omega) (by omega))
  have eq := path (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at eq
  have bound (i : Nat) (hi : i≤N) : J i≤2*N := by dsimp [J,sideFace,N]; split <;> omega
  have hn : 0<N := Val.srcN_pos x src hx
  have ea : u (J a) r=V (J a) ka := ha ▸ sourceU_corner N hn V (J a) (bound a (by omega)) ka
  have eb : u (J b) r=V (J b) kb := hbv ▸ sourceU_corner N hn V (J b) (bound b hb) kb
  rw [ea,eb] at eq
  simpa only [V,sourceFrameField,pull_identity,faceId] using eq

theorem retained_root_positions (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (mask : W) (hr : RouteValid (Labels.mesh x) mask (traversal (Labels.mesh x) mask))
    (Bod : Nat → Triangle Rat) (hBod : Unfolding (Labels.recordInput x mask) Bod)
    (ord : Nat → Order)
    (hord : ∀ f, f≤2*srcN x → ∀ k : Fin 3, Labels.recordLabel x mask
      (Labels.faceInTree x mask f) ((ord f).index k)=SourceFlat.label (srcN x) f k)
    (r a b : Nat) (hr2 : r<2) (hab : a≤b) (hb : b≤srcN x)
    (ka kb : Fin 3) (ha : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ka=r)
    (hbv : SourceFlat.label (srcN x) (sideFace (srcN x) r b) kb=r)
    (hkeep : ∀ i, a≤i → i<b → bit (BE.SW (srcN x) mask) (3*i+1+r)=true) :
    let J := fun i => sideFace (srcN x) r i
    let faceId := Labels.faceInTree x mask
    corner (Bod (faceId (J a))) ((ord (J a)).index ka)=
      corner (Bod (faceId (J b))) ((ord (J b)).index kb) := by
  exact retained_root_fields x src hx mask hr (fun f k => corner (Bod f) k)
    (fun i hi hlt => (hBod.1 i hi hlt).2) ord hord r a b hr2 hab hb ka kb ha hbv hkeep

theorem support_mass_paid (J L N T : Nat) (ht : 0<T) : 2*FwdN.muStar J L N T≤(1/32)*halfMass T := by
  have hp := Rat.natCast_pos.mpr ht
  have h1 : (1:Rat)≤T := by exact_mod_cast ht
  have hc : (128:Rat)*(2:Rat)^600≤power 1837 := by decide +kernel
  have hs := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (power_pos 1837))
  have hh := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans hc (by simpa using hs)) (Rat.le_of_lt hp)
  have hd : (0:Rat)<128*(2:Rat)^600*(T:Rat) := Rat.mul_pos (by decide +kernel) hp
  have hi := one_div_anti _ _ hd hh
  have lim : FwdN.muStar J L N T≤1/(power 1837*((T:Rat)*(T:Rat))) :=
    Rat.le_trans (show FwdN.muStar J L N T≤_ from Std.min_le_right) Std.min_le_right
  rw [Rat.mul_assoc] at hi
  unfold halfMass nu
  simp only [Rat.div_def,Rat.inv_mul_rev] at hi lim ⊢
  grind only

#print axioms retained_root_positions
#print axioms support_mass_paid
end ConvexUnfolding.SectionK.SourceSpokes
