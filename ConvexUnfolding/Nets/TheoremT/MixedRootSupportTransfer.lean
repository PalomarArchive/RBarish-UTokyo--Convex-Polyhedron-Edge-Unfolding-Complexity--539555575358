module
public import ConvexUnfolding.Nets.Unfoldings.CornerRowAxis
public import ConvexUnfolding.Nets.TheoremT.CorTBridge

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

The actual separator of a boundary face and an exterior face already
places the boundary root on its weakly positive side. A source walk
adding more than twice the first-order error places the new root strictly
on that same side, even when the boundary root has zero reference row.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib
open ConvexUnfolding.SectionI.Fib.FwdK ConvexUnfolding.SectionI.Fib.H2W
open ConvexUnfolding.SectionK.SourcePairs

private theorem signed_zero_row (F : Nat) (X L : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (C Γ : Rat) (hT : CorTF F X L V (AdmW 4) C Γ) (f g : Nat) (hf : f<F) (hg : g<F)
    (a b c : Wt) (ha : AdmW 4 a) (hb : AdmW 4 b) (hc : AdmW 4 c)
    (sg : Rat) (hsg : sg=1 ∨ sg= -1) (h0 : Dval L f g a b c=0)
    (h1 : Γ<sg*D1val L V f g a b c) : 0<sg*Dval X f g a b c := by
  rcases hsg with rfl|rfl
  · simp only [Rat.one_mul] at h1 ⊢
    exact hT.2 f g a b c hf hg ha hb hc h0 h1
  · have h := hT.2 f g b a c hf hg hb ha hc (by rw [dval_swap,h0]; grind)
        (by rw [d1val_swap]; grind)
    rw [dval_swap] at h
    grind

theorem transfer_support_root (F : Nat) (X L : Nat → Triangle Rat) (V : Nat → Fin 3 → Point Rat)
    (C Γ : Rat) (hT : CorTF F X L V (AdmW 4) C Γ)
    (f b g : Nat) (hf : f<F) (hb : b<F) (hg : g<F) (a e rb rg : Fin 3)
    (sg : Rat) (hsg : sg=1 ∨ sg= -1)
    (same : corner (L b) rb=corner (L g) rg)
    (zero : orient (corner (L f) a) (corner (L f) e) (corner (L b) rb)=0)
    (weak : 0≤sg*orient (corner (X f) a) (corner (X f) e) (corner (X b) rb))
    (reserve : 2*Γ<sg*det (sub (corner (L f) e) (corner (L f) a)) (sub (V g rg) (V b rb))) :
    0<sg*orient (corner (X f) a) (corner (X f) e) (corner (X g) rg) := by
  let w := cornerWeight
  have adm (i : Fin 3) := FwdB2.admW_U3 4 (by decide) _ (cornerWeight_mem i)
  have db : Dval L f b (w a) (w e) (w rb)=0 := by simpa only [dval_orient,w,carry_weight] using zero
  have dg : Dval L f g (w a) (w e) (w rg)=0 := by simpa only [dval_orient,w,carry_weight,←same] using db
  let B := D1val L V f b (w a) (w e) (w rb)
  let G := D1val L V f g (w a) (w e) (w rg)
  have difference : G-B=det (sub (corner (L f) e) (corner (L f) a)) (sub (V g rg) (V b rb)) := by
    simp only [G,B,w,D1val,carry_weight,CP.corner_cornerTri,←same,sub,det]
    grind only
  have lower : -Γ≤sg*B := by
    apply Classical.byContradiction; intro h
    have flip : -sg=1 ∨ -sg= -1 := by rcases hsg with rfl|rfl <;> decide +kernel
    have n : Γ<(-sg)*B := by grind only
    have ex := signed_zero_row F X L V C Γ hT f b hf hb _ _ _ (adm a) (adm e) (adm rb) _ flip db n
    simp only [dval_orient,w,carry_weight] at ex
    grind only
  have goal : Γ<sg*G := by
    rw [←difference] at reserve
    grind only
  have ex := signed_zero_row F X L V C Γ hT f g hf hg _ _ _ (adm a) (adm e) (adm rg) _ hsg dg goal
  simpa only [dval_orient,w,carry_weight] using ex

#print axioms transfer_support_root
end ConvexUnfolding.SectionK.MixedFaces
