module

public import ConvexUnfolding.Nets.Assembly.Common

/-! Quadratic bit budgets for the schedule and for evaluated construction registers. -/
@[expose] public section
namespace ConvexUnfolding.FineGrained

open SectionI SectionI.Interface SectionJ.Assembly

private theorem square_mono {a b : Nat} (h : a ≤ b) : a^2 ≤ b^2 := by
  simpa only [Nat.pow_two] using Nat.mul_le_mul h h

private theorem mul_square (a b : Nat) : (a*b)^2 = a^2*b^2 := by
  simp only [Nat.pow_two]; ac_rfl

/-- A uniform quadratic majorant for the scalar budget of all scheduled facet expressions,
including the physical squeeze and doubled area. -/
theorem scheduled_field_budget : ∃ D : Nat, ∀ (x : W) (src : BinarySource.Source)
    (_ : BinarySource.parse x = some src),
    let k := (Con.schedule height x).k
    let b := Reg.c1F * (k + (x.length + height x)^2) + Reg.d1F
    b + k + 2 ≤ D*(x.length+1)^2 := by
  let A := 1415000
  let c := Reg.cKOf Reg.sizeK.1
  let d := Reg.dKOf Reg.sizeK.2
  let K := c*A^2+d
  refine ⟨Reg.c1F*(K+A^2)+Reg.d1F+K+2, ?_⟩
  intro x src hx
  dsimp only
  let X := (x.length+1)^2
  have hX : 1 ≤ X := by simp [X, Nat.pow_two, Nat.add_mul, Nat.mul_add] <;> omega
  have const (v : Nat) : v ≤ v*X := by simpa using Nat.mul_le_mul_left v hX
  have hh : height x = 528*x.length + 1413866 := Ext.coeffHeight_eq x
  have hA : 2*x.length+1+height x ≤ A*(x.length+1) := by dsimp only [A]; omega
  have hA' : x.length+height x ≤ A*(x.length+1) := by omega
  have hs := square_mono hA
  have hs' := square_mono hA'
  rw [mul_square] at hs hs'
  obtain ⟨o,ho⟩ := Reg.reference_some height hx
  have hpower := (Con.physicalBody_spec height x src hx o ho).1
  have hk := Reg.kBound_final x src hx o ho
  change _ ≤ (Reg.quadW c d (Complexity.pairWords x (List.replicate (height x) true))).length at hk
  have hk' := Nat.le_trans (Nat.le_of_eq hpower) hk
  clear hk
  rw [Reg.quadW_spec, List.length_replicate, Complexity.pairWords_length,
    List.length_replicate, ←Nat.pow_two] at hk'
  have hK : (Con.schedule height x).k ≤ K*X := by
    apply Nat.le_trans hk'
    simpa only [K, Nat.add_mul, Nat.mul_assoc, X] using Nat.add_le_add (Nat.mul_le_mul_left c hs) (const d)
  have hsum := Nat.add_le_add hK hs'
  have hsum' : (Con.schedule height x).k + (x.length+height x)^2 ≤ (K+A^2)*X := by
    simpa only [Nat.add_mul,X] using hsum
  have result := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left Reg.c1F hsum') (const Reg.d1F)) hK) (const 2)
  simpa only [Nat.add_mul,Nat.mul_assoc,X] using result

end ConvexUnfolding.FineGrained
