module
public import ConvexUnfolding.Nets.Fibers.FwdTri

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Transferring separation across a shared edge

If a segment from a point of a distant face to the third corner crosses
the common edge, any separating line for the neighbouring face and the
distant face also separates the triangle on this side of the edge.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics
open ConvexUnfolding.SectionI.Fib

private theorem opposite_line (a b p : Point Rat) : orient b a p= -orient a b p := by
  unfold orient; grind

private def Separates (s g : Triangle Rat) (u v : Point Rat) : Prop :=
  (∀ p, Closed s p → 0≤orient u v p) ∧ (∀ p, Closed g p → orient u v p≤0) ∧
    ∃ w, orient u v w≠0

private theorem reverse_separator (s g : Triangle Rat) (u v : Point Rat) (h : Separates g s u v) :
    Separates s g v u := by
  obtain ⟨a,b,w,hw⟩ := h
  refine ⟨fun p hp => ?_,fun p hp => ?_,w,?_⟩ <;> rw [opposite_line]
  · have := b p hp; grind
  · have := a p hp; grind
  · grind

private theorem line_of_axis (s g : Triangle Rat) (hs : Counterclockwise s)
    (h : ExteriorCorners s.a s.b g ∨ ExteriorCorners s.b s.c g ∨ ExteriorCorners s.c s.a g) :
    ∃ u v, Separates s g u v := by
  have pos (p : Point Rat) (hp : Closed s p) := (closed_iff_weakEdges s p hs).mp hp
  have cyc : orient s.b s.c s.a=orient s.a s.b s.c ∧ orient s.c s.a s.b=orient s.a s.b s.c := by
    unfold orient; constructor <;> grind
  change 0<orient s.a s.b s.c at hs
  rcases h with h|h|h
  · exact ⟨s.a,s.b,fun p hp => (pos p hp).1,fun p hp => closed_in_exterior _ _ _ _ h hp,
      s.c,Rat.ne_of_gt hs⟩
  · exact ⟨s.b,s.c,fun p hp => (pos p hp).2.1,fun p hp => closed_in_exterior _ _ _ _ h hp,
      s.a,cyc.1 ▸ Rat.ne_of_gt hs⟩
  · exact ⟨s.c,s.a,fun p hp => (pos p hp).2.2,fun p hp => closed_in_exterior _ _ _ _ h hp,
      s.b,cyc.2 ▸ Rat.ne_of_gt hs⟩

private theorem line_of_disjoint (s g : Triangle Rat) (hs : Counterclockwise s)
    (hg : Counterclockwise g) (hd : InteriorsDisjoint s g) : ∃ u v, Separates s g u v := by
  rcases (FwdT.interiorsDisjoint_iff_edgeSeparated s g hs hg).mp hd with h|h|h|h
  · exact line_of_axis s g hs (Or.inl h)
  · exact line_of_axis s g hs (Or.inr (Or.inl h))
  · exact line_of_axis s g hs (Or.inr (Or.inr h))
  · obtain ⟨u,v,h⟩ := line_of_axis g s hg h
    exact ⟨v,u,reverse_separator s g _ _ h⟩

/-- Positive crossing at each end forces the free target corner onto the
strict neighbour side of every separating line. -/
private theorem crossing_support (a b c w u v : Point Rat)
    (A : 0≤orient u v a) (B : 0≤orient u v b) (W : orient u v w≤0)
    (hk : ∃ k, orient u v k≠0) (hs : 0<orient a b c) (hop : orient a b w<0)
    (h1 : 0<orient w c a) (h2 : orient w c b<0) : 0<orient u v c := by
  let S : Triangle Rat := ⟨a,b,c⟩
  have coord : orient u v a*(-orient w c b)+orient u v b*orient w c a=
      orient u v c*(-orient a b w)+orient u v w*orient a b c := by unfold orient; grind
  apply Classical.byContradiction; intro hh
  have C : orient u v c≤0 := by grind
  have hn : 0< -orient a b w := by grind
  have hm : 0< -orient w c b := by grind
  have hC := Rat.mul_le_mul_of_nonneg_right C (Rat.le_of_lt hn)
  have hW := Rat.mul_le_mul_of_nonneg_right W (Rat.le_of_lt hs)
  have hA := Rat.mul_nonneg A (Rat.le_of_lt hm)
  have hB := Rat.mul_nonneg B (Rat.le_of_lt h1)
  have za : orient u v a=0 := by
    have hp : orient u v a*(-orient w c b)=0 := by grind
    exact (Rat.mul_eq_zero.mp hp).resolve_right (Rat.ne_of_gt hm)
  have zb : orient u v b=0 := by
    have hp : orient u v b*orient w c a=0 := by grind
    exact (Rat.mul_eq_zero.mp hp).resolve_right (Rat.ne_of_gt h1)
  have zc : orient u v c=0 := by
    have hp : orient u v c*(-orient a b w)=0 := by grind
    exact (Rat.mul_eq_zero.mp hp).resolve_right (Rat.ne_of_gt hn)
  obtain ⟨k,hk⟩ := hk
  apply hk
  have ndeg : orient S.a S.b S.c≠0 := Rat.ne_of_gt hs
  have recon := congrArg (orient u v) (barycentric_reconstruction S k ndeg)
  rw [orient_combination _ _ _ _ _ _ (barycentric_sum S k ndeg)] at recon
  dsimp only [S] at recon
  rw [za,zb,zc] at recon
  grind

/-- Every closed contact of the tested face with the new triangle lies
on its shared edge with the neighbouring face. -/
theorem closed_hinge_barrier (a b c w : Point Rat) (t g : Triangle Rat)
    (ht : Counterclockwise t) (hg : Counterclockwise g) (hd : InteriorsDisjoint t g)
    (ha : Closed t a) (hb : Closed t b) (hw : Closed g w)
    (hs : 0<orient a b c) (hop : orient a b w<0)
    (h1 : 0<orient w c a) (h2 : orient w c b<0) :
    ∀ p, Closed (⟨a,b,c⟩ : Triangle Rat) p → Closed g p →
      Closed t p ∧ orient a b p=0 := by
  obtain ⟨u,v,hT,hG,k,hk⟩ := line_of_disjoint t g ht hg hd
  have A := hT a ha
  have B := hT b hb
  have C := crossing_support a b c w u v A B (hG w hw) ⟨k,hk⟩ hs hop h1 h2
  rintro p ⟨x,y,z,hx,hy,hz,hsum,hp⟩ hpg
  have hh := hG p hpg
  rw [hp,orient_combination _ _ _ _ _ _ hsum] at hh
  change x*orient u v a+y*orient u v b+z*orient u v c≤0 at hh
  have hA := Rat.mul_nonneg hx A
  have hB := Rat.mul_nonneg hy B
  have hC := Rat.mul_nonneg hz (Rat.le_of_lt C)
  have he : z*orient u v c=0 := by grind
  have zero := (Rat.mul_eq_zero.mp he).resolve_right (Rat.ne_of_gt C)
  subst z
  have side (i j : Point Rat) (a' : 0≤orient i j a) (b' : 0≤orient i j b) :
      0≤orient i j p := by
    rw [hp,orient_combination _ _ _ _ _ _ hsum]
    have := Rat.mul_nonneg hx a'
    have := Rat.mul_nonneg hy b'
    change 0≤x*orient i j a+y*orient i j b+0*orient i j c
    grind
  have ea := (closed_iff_weakEdges t a ht).mp ha
  have eb := (closed_iff_weakEdges t b ht).mp hb
  refine ⟨(closed_iff_weakEdges t p ht).mpr
    ⟨side _ _ ea.1 eb.1,side _ _ ea.2.1 eb.2.1,side _ _ ea.2.2 eb.2.2⟩,?_⟩
  rw [hp,orient_ab_combination (⟨a,b,c⟩ : Triangle Rat) _ _ _ hsum,Rat.zero_mul]

/-- Strict interior disjointness propagates by the same crossing. -/
theorem hinge_barrier (a b c w : Point Rat) (t g : Triangle Rat)
    (ht : Counterclockwise t) (hg : Counterclockwise g) (hd : InteriorsDisjoint t g)
    (ha : Closed t a) (hb : Closed t b) (hw : Closed g w)
    (hs : 0<orient a b c) (hop : orient a b w<0)
    (h1 : 0<orient w c a) (h2 : orient w c b<0) :
    InteriorsDisjoint (⟨a,b,c⟩ : Triangle Rat) g := by
  rintro p ⟨hp,hq⟩
  have h := (closed_hinge_barrier a b c w t g ht hg hd ha hb hw hs hop h1 h2 p
    (interior_closed _ p hp) (interior_closed g p hq)).2
  have hh := ((interior_iff_strictEdges (⟨a,b,c⟩ : Triangle Rat) p hs).mp hp).1
  change 0<orient a b p at hh
  grind

#print axioms closed_hinge_barrier
#print axioms hinge_barrier
end ConvexUnfolding.SectionK.MixedFaces
