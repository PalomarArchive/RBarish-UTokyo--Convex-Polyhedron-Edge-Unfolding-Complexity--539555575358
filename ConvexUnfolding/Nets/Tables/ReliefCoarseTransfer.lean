module
public import ConvexUnfolding.Nets.Tables.ReliefPacketPropagation

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Effect of a slope perturbation on one nominal hinge

The two compared fields use the same template edge. The differences of
their rotation and translation increments are proportional to the slope
perturbation, uniformly in the incoming rigid motions.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT

abbrev Magn (m : Rat) (v : Q2) := VectorBox 0 m v

theorem zeroGrid {q m : Rat} (h : Bounded q m) : ScalarBox 0 m q :=
  ⟨⟨0,by simp only [Rat.zero_mul]; rfl⟩,h⟩

theorem Magn.mono {m n : Rat} {v : Q2} (h : Magn m v) (hm : m≤n) : Magn n v :=
  ⟨h.1.mono hm,h.2.mono hm⟩

private theorem half0 {m x : Rat} (h : ScalarBox 0 m x) : ScalarBox 0 (m/2) (x/2) := by
  simpa only [Rat.mul_zero] using h.half

private theorem scale0 {a m n : Rat} {b : Q2} (ha : ScalarBox 0 m a) (hb : Magn n b) :
    Magn (m*n) (scale2 a b) := by
  simpa only [Magn,scale2,Rat.mul_zero] using vector_scale ha hb

private theorem det0 {m n : Rat} {a b : Q2} (ha : Magn m a) (hb : Magn n b) :
    ScalarBox 0 (2*m*n) (det2 a b) := by
  simpa only [det2,Rat.mul_zero] using vector_det ha hb

private theorem dot0 {m n : Rat} {a b : Q2} (ha : Magn m a) (hb : Magn n b) :
    ScalarBox 0 (2*m*n) (dot2 a b) := by
  simpa only [dot2,Rat.mul_zero] using vector_dot ha hb

theorem perturbed_strain {u v p : Q2} {s : Rat} (hu : Magn 4 u) (hv : Magn 4 v)
    (hd : Magn s (sub2 u v)) (hp : Magn 8 p) :
    Magn (64*s) (sub2 (strain u p) (strain v p)) := by
  have h1 := scale0 (half0 (dot0 hu hp)) hd
  have h2 := scale0 (half0 (dot0 hd hp)) hv
  have hh := vector_add h1 h2
  have he : sub2 (strain u p) (strain v p)=add2
      (scale2 (dot2 u p/2) (sub2 u v)) (scale2 (dot2 (sub2 u v) p/2) v) := by
    apply Prod.ext <;> simp only [strain,sub2,add2,scale2,dot2] <;> grind
  rw [he]
  change Magn _ (add2 _ _) at hh
  exact hh.mono (by grind)

theorem perturbed_det {u v u' v' : Q2} {s : Rat} (hu : Magn 4 u) (hv' : Magn 4 v')
    (h0 : Magn s (sub2 u u')) (h1 : Magn s (sub2 v v')) :
    ScalarBox 0 (8*s) (det2 u v/2-det2 u' v'/2) := by
  have hh := half0 ((det0 hu h1).add (det0 h0 hv'))
  have he : det2 u v/2-det2 u' v'/2=(det2 u (sub2 v v')+det2 (sub2 u u') v')/2 := by
    simp only [det2,sub2]; grind
  rw [he]
  exact hh.mono (by grind)

def shiftIncrement (u v p : Q2) := add2 (sub2 (strain u p) (strain v p)) (scale2 (det2 u v/2) (J2 p))

theorem perturbed_shift {u v u' v' p : Q2} {s : Rat} (hu : Magn 4 u) (hv : Magn 4 v)
    (hu' : Magn 4 u') (hv' : Magn 4 v') (h0 : Magn s (sub2 u u')) (h1 : Magn s (sub2 v v'))
    (hp : Magn 8 p) : Magn (192*s) (sub2 (shiftIncrement u v p) (shiftIncrement u' v' p)) := by
  have hh := vector_add (vector_sub (perturbed_strain hu hu' h0 hp) (perturbed_strain hv hv' h1 hp))
    (scale0 (perturbed_det hu hv' h0 h1) (vector_J hp))
  have he : sub2 (shiftIncrement u v p) (shiftIncrement u' v' p)=add2
      (sub2 (sub2 (strain u p) (strain u' p)) (sub2 (strain v p) (strain v' p)))
      (scale2 (det2 u v/2-det2 u' v'/2) (J2 p)) := by
    apply Prod.ext <;> simp only [shiftIncrement,sub2,add2,scale2] <;> grind
  rw [he]
  change Magn _ (add2 _ _) at hh
  exact hh.mono (by grind)

#print axioms perturbed_strain
#print axioms perturbed_det
#print axioms perturbed_shift
end ConvexUnfolding.SectionK.ReliefPackets
