module
public import ConvexUnfolding.Nets.Unfoldings.ReferenceAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Separation by a strict side with first-order tests at shared endpoints

Reference corners may coincide with either end of the supporting edge.
In those cases the determinant derivative uses the relative velocities
at the coincident point. Both terms transform by the same rigid frame.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourcePairs
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ.Development
noncomputable section

def CornerAxis (ds dr : Rat) (A B : Triangle Rat) (F G : Fin 3 → Point Rat) : Prop :=
  ∃ p q : Fin 3, (∀ k : Fin 3, 0≤orient (corner A p) (corner A q) (corner A k)) ∧
    ∀ k : Fin 3, ds≤ -orient (corner A p) (corner A q) (corner B k) ∨
      ∃ l : Fin 3, (l=p ∨ l=q) ∧ corner B k=corner A l ∧
        dr≤ -det (sub (corner A q) (corner A p)) (sub (G k) (F l))

theorem corner_derivative (L : Nat → Triangle Rat) (U : Nat → Fin 3 → Point Rat)
    (i j : Nat) (p q k l : Fin 3) (hl : l=p ∨ l=q) (h : corner (L j) k=corner (L i) l) :
    D1val L U i j (cornerWeight p) (cornerWeight q) (cornerWeight k)=
      det (sub (corner (L i) q) (corner (L i) p)) (sub (U j k) (U i l)) := by
  simp only [D1val,carry_weight,CP.corner_cornerTri,h]
  rcases hl with rfl|rfl <;> unfold sub det <;> grind

theorem corner_axis_cert (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (A B : Triangle Rat) (F G : Fin 3 → Point Rat) (d r : Rat) (hax : CornerAxis d r A B F G)
    (Lay : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (i j : Nat) (a b : Order)
    (ha : ∀ k, corner (Lay i) (a.index k)=normalize s t (corner A k))
    (hb : ∀ k, corner (Lay j) (b.index k)=normalize s t (corner B k))
    (hF : ∀ k, pullVector s t (V i (a.index k))=F k)
    (hG : ∀ k, pullVector s t (V j (b.index k))=G k) :
    FwdB.CertAny Lay V (AdmW 4) i j d r := by
  let χ := orient t.a t.b t.c/orient s.a s.b s.c
  have hχ : χ=1 ∨ χ= -1 := normalize_sign s t hs hg
  have hsg : -χ=1 ∨ -χ= -1 := by rcases hχ with h|h <;> rw [h] <;> decide +kernel
  have area (u v w : Point Rat) :
      (-χ)*orient (normalize s t u) (normalize s t v) (normalize s t w)= -orient u v w := by
    rw [normalize_orient s t hs hg]
    change -χ*(χ*orient u v w)=_
    rcases hχ with h|h <;> rw [h] <;> grind
  obtain ⟨p,q,hin,hout⟩ := hax
  let wa := cornerWeight (a.index p)
  let wb := cornerWeight (a.index q)
  have ma := cornerWeight_mem (a.index p)
  have mb := cornerWeight_mem (a.index q)
  refine ⟨wa,wb,-χ,bary_U3 _ ma,bary_U3 _ mb,FwdB2.admW_U3 4 (by decide) _ ma,
    FwdB2.admW_U3 4 (by decide) _ mb,hsg,?_,?_⟩
  · intro w hw
    obtain ⟨k,rfl⟩ := weight_exhaustive w hw
    generalize he : b.inverse.index k=n
    have hk : b.index n=k := by rw [←he,inverse_index]
    rw [←hk]
    rcases hout n with h|⟨l,hl,hpos,hd⟩
    · left
      rw [dval_orient,carry_weight,carry_weight,carry_weight,ha,ha,hb,area]
      exact h
    · right
      have hsame : corner (Lay j) (b.index n)=corner (Lay i) (a.index l) := by rw [hb,ha,hpos]
      constructor
      · rw [dval_orient,carry_weight,carry_weight,carry_weight,hsame]
        rcases hl with rfl|rfl <;> unfold orient <;> grind
      · have hder := corner_derivative Lay V i j (a.index p) (a.index q) (b.index n) (a.index l)
          (hl.imp (congrArg a.index) (congrArg a.index)) hsame
        rw [hder]
        have ht := pullVector_det s t hs hg
          (sub (corner (Lay i) (a.index q)) (corner (Lay i) (a.index p))) (sub (V j (b.index n)) (V i (a.index l)))
        change _=χ*_ at ht
        have edge : pullVector s t (sub (corner (Lay i) (a.index q)) (corner (Lay i) (a.index p)))=
            sub (corner A q) (corner A p) := by
          rw [ha,ha,normalize_difference]
          exact pullVector_linearNormalize s t hs hg _
        rw [edge,pullVector_sub,hG,hF] at ht
        grind
  · intro w hw
    obtain ⟨k,rfl⟩ := weight_exhaustive w hw
    have h := ha (a.inverse.index k)
    rw [inverse_index] at h
    rw [dval_orient,carry_weight,carry_weight,carry_weight,ha,ha,h,area]
    have := hin (a.inverse.index k)
    grind

#print axioms corner_axis_cert
end
end ConvexUnfolding.SectionK.SourcePairs
