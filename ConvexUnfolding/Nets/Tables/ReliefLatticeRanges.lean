module
public import ConvexUnfolding.Nets.Tables.ReliefWindingLattice

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Bounds on each transformed winding coordinate near a possible contact
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

theorem mag_nonneg (a : Int) : 0≤mag a := by unfold mag; split <;> omega
theorem mag_limits (a : Int) : -mag a≤a ∧ a≤mag a := by unfold mag; split <;> omega

private theorem product_limits (a k : Int) (h : Nat) (hk : -(h:Int)≤k ∧ k≤(h:Int)) :
    -(h*mag a)≤k*a ∧ k*a≤h*mag a := by
  unfold mag; split
  · rename_i ha
    have b1 := Int.mul_le_mul_of_nonpos_right hk.1 (Int.le_of_lt ha)
    have b2 := Int.mul_le_mul_of_nonpos_right hk.2 (Int.le_of_lt ha)
    simp only [Int.mul_neg,Int.neg_mul] at *; omega
  · rename_i ha
    have b1 := Int.mul_le_mul_of_nonneg_right hk.1 (by omega : 0≤a)
    have b2 := Int.mul_le_mul_of_nonneg_right hk.2 (by omega : 0≤a)
    simp only [Int.neg_mul] at *; omega

theorem linear_limits (n : Nat) (k f : Nat → Int) (H : Nat → Nat)
    (hk : ∀ i, i<n → -(H i:Int)≤k i ∧ k i≤(H i:Int)) :
    let s := total n (fun i => k i*f i)
    let b := total n (fun i => H i*mag (f i))
    (-b≤s ∧ s≤b) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have old := ih (fun i hi => hk i (by omega))
    have cur := product_limits (f n) (k n) (H n) (hk n (by omega))
    dsimp only [total]; omega

def scalarRadius (gs : List Generator) (f : Nat → Int) :=
  total gs.length (fun i => (gen gs i).bound*mag (f i))

def upperOffset (gs : List Generator) (p : Pair) (e : Int) :=
  mag p.2+scalarRadius gs (fun i => (gen gs i).offset)+e

def delta (m c : Int) (gs : List Generator) (ax : Axis) (B : Int) :=
  mag c*B+scalarRadius gs (fun j => m*coeff ax.inverse j-c*(gen gs j).slope)

def interval (m c : Int) (gs : List Generator) (p : Pair) (e : Int) (ax : Axis) : Int × Int :=
  let d := delta m c gs ax (upperOffset gs p e)
  (-((c*p.1+d)/m),(-c*p.1+d)/m)

private theorem symmetric_product (c x B : Int) (h : -B≤x ∧ x≤B) :
    -(mag c*B)≤c*x ∧ c*x≤mag c*B := by
  unfold mag; split
  · rename_i hc
    have a := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hc) h.1
    have b := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt hc) h.2
    rw [Int.mul_neg] at a
    rw [Int.neg_mul]; omega
  · rename_i hc
    have a := Int.mul_le_mul_of_nonneg_left h.1 (by omega : 0≤c)
    have b := Int.mul_le_mul_of_nonneg_left h.2 (by omega : 0≤c)
    rw [Int.mul_neg] at a; omega

theorem coordinate_bounds (gs : List Generator) (p : Pair) (e m c : Int) (hm : 0<m)
    (ax : Axis) (k : Nat → Int) (hk : Bounded gs k)
    (near : let a := p.1+total gs.length (fun i => k i*(gen gs i).slope)
      (-upperOffset gs p e≤a ∧ a≤upperOffset gs p e)) :
    (interval m c gs p e ax).1≤ transformed gs.length ax k ∧
      transformed gs.length ax k≤(interval m c gs p e ax).2 := by
  let n := gs.length
  let A := p.1+total n (fun i => k i*(gen gs i).slope)
  let z := transformed n ax k
  let d := delta m c gs ax (upperOffset gs p e)
  have top := symmetric_product c A (upperOffset gs p e) near
  let f := fun j => m*coeff ax.inverse j-c*(gen gs j).slope
  have res := linear_limits n k f (fun j => (gen gs j).bound) hk
  have eqn : total n (fun j => k j*f j)=m*z-c*(A-p.1) := by
    have sub : A-p.1=total n (fun i => k i*(gen gs i).slope) := by dsimp only [A]; omega
    rw [sub]; dsimp only [z,transformed]
    rw [←total_scale,←total_scale,←total_sub]
    apply total_congr; intro j hj; dsimp only [f]; grind only
  change -scalarRadius gs f≤total n (fun j => k j*f j) ∧ total n (fun j => k j*f j)≤scalarRadius gs f at res
  rw [eqn,Int.mul_sub] at res
  have upper : z*m≤ -c*p.1+d := by dsimp only [d,delta]; change _≤ -c*p.1+(mag c*upperOffset gs p e+scalarRadius gs f); rw [Int.neg_mul,Int.mul_comm z]; omega
  have lower : (-z)*m≤c*p.1+d := by dsimp only [d,delta]; change _≤ c*p.1+(mag c*upperOffset gs p e+scalarRadius gs f); rw [Int.neg_mul,Int.mul_comm z]; omega
  have hu := (Int.le_ediv_iff_mul_le hm).mpr upper
  have hl := (Int.le_ediv_iff_mul_le hm).mpr lower
  change -((c*p.1+d)/m)≤z ∧ z≤(-c*p.1+d)/m
  omega

#print axioms coordinate_bounds
end ConvexUnfolding.SectionK.WindingGap.Lattice
