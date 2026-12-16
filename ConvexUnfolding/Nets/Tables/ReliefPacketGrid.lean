module
public import ConvexUnfolding.Polyhedron.CircuitBounds
public import ConvexUnfolding.Nets.TheoremT.ExteriorGridAlgebra
public import ConvexUnfolding.Development.RationalHeight

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Shared denominators and magnitudes in the nominal hinge recurrence

Addition preserves a common denominator. Products multiply denominators
and division by two doubles the common denominator.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionC.CircuitBounds
open ConvexUnfolding.RationalHeight

structure ScalarBox (D M x : Rat) : Prop where
  integral : ∃ a : Int, D*x=(a:Rat)
  magnitude : Bounded x M

theorem ScalarBox.zero (D M : Rat) (h : 0≤M) : ScalarBox D M 0 :=
  ⟨⟨0,by simp only [Rat.mul_zero]; rfl⟩,bounded_zero M h⟩

theorem ScalarBox.mono {D M M' x : Rat} (a : ScalarBox D M x) (h : M≤M') : ScalarBox D M' x :=
  ⟨a.integral,bounded_mono _ _ _ a.magnitude h⟩

theorem ScalarBox.neg {D M x : Rat} (a : ScalarBox D M x) : ScalarBox D M (-x) := by
  obtain ⟨i,hi⟩ := a.integral
  exact ⟨⟨-i,by simp only [Rat.intCast_neg,Rat.mul_neg,hi]⟩,bounded_neg _ _ a.magnitude⟩

theorem ScalarBox.add {D M N x y : Rat} (a : ScalarBox D M x) (b : ScalarBox D N y) :
    ScalarBox D (M+N) (x+y) := by
  obtain ⟨i,hi⟩ := a.integral
  obtain ⟨j,hj⟩ := b.integral
  exact ⟨⟨i+j,by simp only [Rat.intCast_add,Rat.mul_add,hi,hj]⟩,bounded_add _ _ _ _ a.magnitude b.magnitude⟩

theorem ScalarBox.sub {D M N x y : Rat} (a : ScalarBox D M x) (b : ScalarBox D N y) :
    ScalarBox D (M+N) (x-y) := by
  obtain ⟨i,hi⟩ := a.integral
  obtain ⟨j,hj⟩ := b.integral
  exact ⟨⟨i-j,by simp only [Rat.intCast_sub,←hi,←hj]; grind⟩,bounded_sub _ _ _ _ a.magnitude b.magnitude⟩

theorem ScalarBox.mul {D E M N x y : Rat} (a : ScalarBox D M x) (b : ScalarBox E N y) :
    ScalarBox (D*E) (M*N) (x*y) := by
  obtain ⟨i,hi⟩ := a.integral
  obtain ⟨j,hj⟩ := b.integral
  exact ⟨⟨i*j,by simp only [Rat.intCast_mul,←hi,←hj]; grind⟩,bounded_mul _ _ _ _ a.magnitude b.magnitude⟩

theorem ScalarBox.half {D M x : Rat} (a : ScalarBox D M x) : ScalarBox (2*D) (M/2) (x/2) := by
  obtain ⟨i,hi⟩ := a.integral
  refine ⟨⟨i,by rw [←hi]; grind⟩,?_⟩
  rcases a.magnitude with ⟨h1,h2⟩
  constructor <;> grind

theorem ScalarBox.multiple {D M x : Rat} (a : ScalarBox D M x) (k : Nat) :
    ScalarBox ((k:Rat)*D) M x := by
  obtain ⟨i,hi⟩ := a.integral
  exact ⟨⟨(k:Int)*i,by simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.mul_assoc,hi]⟩,a.magnitude⟩

def VectorBox (D M : Rat) (p : Rat × Rat) : Prop := ScalarBox D M p.1 ∧ ScalarBox D M p.2

theorem vector_add {D M N : Rat} {p q : Rat × Rat} (a : VectorBox D M p) (b : VectorBox D N q) :
    VectorBox D (M+N) (p.1+q.1,p.2+q.2) := ⟨a.1.add b.1,a.2.add b.2⟩

theorem vector_sub {D M N : Rat} {p q : Rat × Rat} (a : VectorBox D M p) (b : VectorBox D N q) :
    VectorBox D (M+N) (p.1-q.1,p.2-q.2) := ⟨a.1.sub b.1,a.2.sub b.2⟩

theorem vector_scale {D E M N x : Rat} {p : Rat × Rat} (a : ScalarBox D M x) (b : VectorBox E N p) :
    VectorBox (D*E) (M*N) (x*p.1,x*p.2) := ⟨a.mul b.1,a.mul b.2⟩

theorem vector_det {D E M N : Rat} {p q : Rat × Rat} (a : VectorBox D M p) (b : VectorBox E N q) :
    ScalarBox (D*E) (2*M*N) (p.1*q.2-p.2*q.1) := by
  have h := (a.1.mul b.2).sub (a.2.mul b.1)
  rwa [show 2*M*N=M*N+M*N by grind]

theorem vector_dot {D E M N : Rat} {p q : Rat × Rat} (a : VectorBox D M p) (b : VectorBox E N q) :
    ScalarBox (D*E) (2*M*N) (p.1*q.1+p.2*q.2) := by
  have h := (a.1.mul b.1).add (a.2.mul b.2)
  rwa [show 2*M*N=M*N+M*N by grind]

theorem vector_J {D M : Rat} {p : Rat × Rat} (a : VectorBox D M p) : VectorBox D M (-p.2,p.1) :=
  ⟨a.2.neg,a.1⟩

theorem vector_strain {D E M N : Rat} {g p : Rat × Rat} (a : VectorBox D M g) (b : VectorBox E N p) :
    let t := (g.1*p.1+g.2*p.2)/2
    VectorBox ((2*D*D)*E) (M*M*N) (t*g.1,t*g.2) := by
  have h := vector_scale (vector_dot a b).half a
  rwa [show (2*D*D)*E=(2*(D*E))*D by grind,show M*M*N=(2*M*N/2)*M by grind]

#print axioms vector_strain
end ConvexUnfolding.SectionK.ReliefPackets
