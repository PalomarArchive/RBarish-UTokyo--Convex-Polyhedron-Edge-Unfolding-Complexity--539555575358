module
public import ConvexUnfolding.Nets.TheoremT.MixedUpperReference
public import ConvexUnfolding.Nets.TheoremT.MixedRootReferenceGrid
public import ConvexUnfolding.Nets.TheoremT.MixedRootSupportTransfer
public import ConvexUnfolding.Nets.TheoremT.MixedSupportContact

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The upper source port side separates every later source from any exterior
face on its far side. This includes the bottom cap and uses its actual
finite root point when the full source interval is retained.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.MaskPermutation ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.SourceSpokes ConvexUnfolding.SectionK.SourcePairs
open ConvexUnfolding.SectionC.SourceCurvatureMargin
noncomputable section

theorem upper_propagation_contact {x e σ β X C Γ} (src : BinarySource.Source)
    (hf : SectionJ.Fib.DecodedForward x src e σ β)
    (v : RootView x e (FwdC.fwd (Labels.mesh x) x e σ β) X C Γ)
    (hC : C<sideGap x) (hΓ : Γ<rowGap x) (r g a : Nat) (hr : r<2)
    (ha : 0<a) (han : a≤srcN x) (ks kt : Fin 3)
    (hks : SourceFlat.label (srcN x) (sideFace (srcN x) r a) ks=r)
    (labelT : SourceFlat.label (srcN x) r kt=r) :
    let N := srcN x
    let f := sideFace N r a
    let ex := g+(2*N+1)
    (∀ k : Fin 3, orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y ex) k)≤0) →
      RootContact (v.Y f) (v.Y ex) (corner (v.Y r) kt)
        (∀ i, 0≤i → i<a → SectionG.SourcePatchDual.bit (BE.SW N (FwdC.fwd (Labels.mesh x) x e σ β)) (3*i+1+r)=true) := by
  intro N f ex far
  let R := referenceFace (refP v.o) N e
  let P := refP v.o
  let A := SourceFlat.face N P r
  have hn : 0<N := Val.srcN_pos x src hf.1
  have hrN : r≤2*N := by omega
  have hfN : f≤2*N := by dsimp [f,sideFace]; split <;> omega
  have rb : r<nFaces N := by unfold nFaces; omega
  have fb : f<nFaces N := by unfold nFaces; omega
  have start : sideFace N r 0=r := by simp only [sideFace,hn,ite_true,Nat.mul_zero,Nat.zero_add]
  have rr : R r=A := by simp only [R,A,P,referenceFace,if_pos hrN]
  have rf : R f=SourceFlat.face N P f := by simp only [R,P,referenceFace,if_pos hfN]
  obtain ⟨inside,proj,move,hz⟩ := upper_reference_geometry x src hf.1 v.o v.reference r a hr ha han
  have step (k : Fin 3) (hk : SourceFlat.label N f k≠r) :
      0<orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y f) k) := by
    have p : 0<1*orient (corner (R r) 0) (corner (R r) 1) (corner (R f) k) := by
      rw [Rat.one_mul,rr,rf]; exact inside k hk
    have pay := v.paid src hf.1 r f rb fb 0 1 k 1 (Or.inl rfl) p
    have test := v.positive hC r f rb fb 0 1 k 1 (Or.inl rfl) pay
    rw [Rat.one_mul] at test
    exact test
  apply paid_support (v.Y f) (v.Y ex) (corner (v.Y r) 0) (corner (v.Y r) 1) 1 ks (corner (v.Y r) kt)
  · intro k hk
    rw [Rat.one_mul]
    exact step k (fun eq => hk (source_label_injective hn hfN (eq.trans hks.symm)))
  · let k0 := kt
    let k := ks
    have hstart : SourceFlat.label N (sideFace N r 0) k0=r := start.symm ▸ labelT
    have kr : SourceFlat.label N r k0=r := labelT
    have hk : SourceFlat.label N f k=r := hks
    have ptop : corner (R r) k0=P r := by rw [rr,SourceFlat.corner_face,kr]
    have pcur : corner (R f) k=P r := by rw [rf,SourceFlat.corner_face,hk]
    have ccw := v.ccw src hf.1 hf.2.1 hC r rb
    have weak : 0≤orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y r) k0) := by
      have h := signed_cyclic_inside (v.Y r) 1 (by rw [Rat.one_mul]; exact ccw) 0 k0
      rw [Rat.one_mul] at h
      exact h
    have walk := v.walk_marked src hf r 0 a hr (by omega) han k0 k hstart hk (sub (P 2) (P r)) (1/32) (by decide +kernel) proj
    rw [start] at walk
    rcases walk with ⟨keep,eq⟩|jump
    · have h : corner (v.Y r) k0=corner (v.Y f) ks := eq
      refine Or.inr ⟨keep,eq.symm,?_⟩
      rw [Rat.one_mul,←h]
      exact weak
    · have eq := move (v.F r k0) (v.F f k)
      rw [←eq] at jump
      have lim := support_mass_paid (SectionB.FiniteSchedule.rowGapExponent (coeffHeight x))
        (SectionB.FiniteSchedule.compressionBits (coeffHeight x)) N (srcT x) (ReliefSelection.Programs.srcT_pos hf.1)
      have reserve : 2*Γ<1*det (sub (corner (R r) 1) (corner (R r) 0)) (sub (v.F f k) (v.F r k0)) := by
        have ar {p q z w : Rat} (a : p<q) (b : 2*q≤z) (c : z≤w) : 2*p<w := by grind only
        rw [Rat.one_mul,rr]; exact ar hΓ lim jump
      have zero : orient (corner (R r) 0) (corner (R r) 1) (corner (R r) k0)=0 := by rw [ptop,rr]; exact hz
      have w : 0≤1*orient (corner (v.Y r) 0) (corner (v.Y r) 1) (corner (v.Y r) k0) := by rw [Rat.one_mul]; exact weak
      have ans := transfer_support_root _ v.Y R v.F C Γ v.rows r r f rb rb fb 0 1 k0 k 1 (Or.inl rfl)
        (ptop.trans pcur.symm) zero w reserve
      exact Or.inl ans
  · simpa only [Rat.one_mul] using far

#print axioms upper_propagation_contact
end
end ConvexUnfolding.SectionK.MixedFaces
