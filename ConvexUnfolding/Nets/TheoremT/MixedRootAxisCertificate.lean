module
public import ConvexUnfolding.Nets.Unfoldings.CornerRowAxis

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

A line carried by arbitrary affine weights starts at a shared corner.
At this corner all variation of its direction drops out of the first
derivative. Its rotation and both corner fields use one inverse rigid frame.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.AffineNormalization ConvexUnfolding.MaskPermutation
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionK.SourcePairs

private theorem at_root_derivative (L : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (i j : Nat) (p k : Fin 3) (w : Wt) (h : corner (L j) k=corner (L i) p) :
    D1val L V i j (cornerWeight p) w (cornerWeight k)=
      det (sub (carry (L i) w) (corner (L i) p)) (sub (V j k) (V i p)) := by
  simp only [D1val,carry_weight,CP.corner_cornerTri,h]
  unfold sub det
  grind

private theorem two_signs_closed (a b : Rat) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    a*b=1 ∨ a*b= -1 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide +kernel

theorem framed_root_certificate (s t : Triangle Rat) (hs : Nondegenerate s) (hg : RootGram s t)
    (L : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat) (i j : Nat)
    (p k : Fin 3) (wb : Wt) (hadm : AdmW 4 wb)
    (u : Point Rat) (sg d row : Rat) (hu : sg=1 ∨ sg= -1)
    (hroot : corner (L j) k=corner (L i) p)
    (hline : pullVector s t (sub (carry (L i) wb) (corner (L i) p))=u)
    (he : ∀ n : Fin 3, sg*det u (pullVector s t (sub (corner (L i) n) (corner (L i) p)))≤0)
    (hz : ∀ n : Fin 3, n≠k → d≤sg*det u (pullVector s t (sub (corner (L j) n) (corner (L i) p))))
    (hrow : row≤sg*det u (pullVector s t (sub (V j k) (V i p)))) :
    FwdB.CertAny L V (AdmW 4) i j d row := by
  let chi := orient t.a t.b t.c/orient s.a s.b s.c
  let line := sub (carry (L i) wb) (corner (L i) p)
  have val (v : Point Rat) : (sg*chi)*det line v=sg*det u (pullVector s t v) := by
    rw [← hline,pullVector_det s t hs hg]
    exact Rat.mul_assoc _ _ _
  have ok := cornerWeight_mem p
  refine ⟨cornerWeight p,wb,sg*chi,bary_U3 _ ok,hadm.1,FwdB2.admW_U3 4 (by decide) _ ok,
    hadm,two_signs_closed _ _ hu (normalize_sign s t hs hg),?_,?_⟩
  · intro w hw
    obtain ⟨n,rfl⟩ := weight_exhaustive w hw
    by_cases h : n=k
    · subst n
      right
      constructor
      · simp only [Dval,carry_weight,hroot]
        unfold det sub; grind
      · rw [at_root_derivative _ _ _ _ _ _ _ hroot]
        exact (val _).symm ▸ hrow
    · left
      rw [Dval,carry_weight,carry_weight]
      exact (val _).symm ▸ hz n h
  · intro w hw
    obtain ⟨n,rfl⟩ := weight_exhaustive w hw
    rw [Dval,carry_weight,carry_weight]
    exact (val _).symm ▸ he n

theorem carried_axis_pullback (s t : Triangle Rat) (L : Triangle Rat) (p : CP.P3)
    (hp : CP.Perm3 p) (w : Wt) (hw : Bary w) (A : Triangle Rat)
    (hA : mapTriangle (inversePoint s t) (CP.pt L p)=A) :
    pullVector s t (sub (carry L (CP.place p w)) (corner L p.1))=sub (carry A w) A.a := by
  rw [←CP.carry_pt L p hp]
  have base := congrArg Triangle.a hA
  change inversePoint s t (corner L p.1)=A.a at base
  rw [←inversePoint_difference,←carry_inversePoint s t (CP.pt L p) w hw,hA,base]

#print axioms framed_root_certificate
#print axioms carried_axis_pullback
end ConvexUnfolding.SectionK.MixedFaces
