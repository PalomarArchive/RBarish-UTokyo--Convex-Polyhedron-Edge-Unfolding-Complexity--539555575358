module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefLatticeCheck

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Completeness of the signed box test on positive integer targets
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

private theorem positive_complete (a b e : Int) (ha : 0≤a) (he : 0≤e)
    (h : ∀ t : Int, 1≤t → separated e (a*t+b)) : positiveSlope a b e=true := by
  unfold positiveSlope
  split
  · rename_i zero
    simpa only [zero,Int.zero_mul,Int.zero_add,separated,decide_eq_true_eq] using h 1 (by decide)
  · rename_i ne
    apply decide_eq_true
    by_cases pos : e<a+b
    · exact Or.inl pos
    · right
      have ap : 0<a := by omega
      have atOne := h 1 (by decide)
      simp only [separated,Int.mul_one] at atOne
      have hk : 1≤(-b)/a := (Int.le_ediv_iff_mul_le ap).2 (by simp only [Int.one_mul]; omega)
      have l := Int.ediv_mul_le (-b) ne
      have u := Int.lt_ediv_add_one_mul_self (-b) ap
      rw [Int.mul_comm] at l u
      have hL := h ((-b)/a) hk
      have hU := h ((-b)/a+1) (by omega)
      unfold separated at hL hU
      exact ⟨by omega,by omega⟩

theorem leaf_complete (p : Pair) (e : Int) (he : 0≤e)
    (h : ∀ t : Int, 1≤t → separated e (p.1*t+p.2)) : leaf p e=true := by
  unfold leaf
  split
  · apply positive_complete _ _ _ (by omega) he
    intro t ht
    have s := h t ht
    simp only [separated,Int.neg_mul] at s ⊢
    omega
  · exact positive_complete _ _ _ (by omega) he h

def BoxSeparated (p : Pair) (e : Int) (cs : List RangeColumn) : Prop :=
  ∀ z : Nat → Int, (∀ i, i<cs.length →
    ((FastTable.ag cs (i)).getD default).lo≤z i ∧ z i≤((FastTable.ag cs (i)).getD default).hi) →
    ∀ t : Int, 1≤t → separated e ((p.1+(boxValue cs z).1)*t+(p.2+(boxValue cs z).2))

private theorem restrict_box (p : Pair) (e : Int) (c : RangeColumn) (cs : List RangeColumn)
    (h : BoxSeparated p e (c::cs)) (k : Int) (lk : c.lo≤k) (uk : k≤c.hi) :
    BoxSeparated (p.1+k*c.slope,p.2+k*c.offset) e cs := by
  intro z hz t ht
  let v : Nat → Int := fun i => match i with | 0 => k | j+1 => z j
  have hv : ∀ i, i<(c::cs).length →
      ((c::cs)[i]?.getD default).lo≤v i ∧ v i≤((c::cs)[i]?.getD default).hi := by
    intro i hi
    cases i with
    | zero => exact ⟨lk,uk⟩
    | succ i => simpa [v] using hz i (by simpa using hi)
  simpa only [v,boxValue,Int.add_assoc] using h v hv t ht

theorem range_check_complete (p : Pair) (e : Int) (cs : List RangeColumn) (he : 0≤e)
    (h : BoxSeparated p e cs) : rangeCheck p e cs=true := by
  induction cs generalizing p with
  | nil =>
    apply leaf_complete p e he
    intro t ht
    simpa only [boxValue,Int.add_zero] using h (fun _ => 0) (by simp) t ht
  | cons c cs ih =>
    unfold rangeCheck
    split
    · rfl
    · split
      · apply ih; exact restrict_box p e c cs h _ (by omega) (by omega)
      · split
        · rename_i z
          apply ih
          simpa [z.1,z.2] using restrict_box p e c cs h c.lo (by omega) (by omega)
        · apply List.all_eq_true.mpr
          intro j hj
          have bound := List.mem_range.mp hj
          apply ih
          exact restrict_box p e c cs h _ (by omega) (by omega)

def checkWith (test : Pair → Int → List RangeColumn → Bool)
    (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p : Pair) (e : Int) : Bool :=
  decide (0<mag (gen gs pivot).slope) && reconstruct axes gs.length (fun i => (gen gs i).slope) &&
    reconstruct axes gs.length (fun i => (gen gs i).offset) && test p e (columns axes pivot gs p e)

theorem solve_sound_with (test : Pair → Int → List RangeColumn → Bool)
    (sound : ∀ p e cs, test p e cs=true → BoxSeparated p e cs)
    (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p r : Pair) (e t : Int)
    (he : 0≤e) (ht : 1≤t) (hr : Reach gs p r) (pass : checkWith test axes pivot gs p e=true) :
    separated e (r.1*t+r.2) := by
  apply solve_sound axes pivot gs p r e t he ht hr
  simp only [solve,checkWith,Bool.and_eq_true] at pass ⊢
  exact ⟨pass.1,range_check_complete _ _ _ he (sound _ _ _ pass.2)⟩

end ConvexUnfolding.SectionK.WindingGap.Lattice
#print axioms ConvexUnfolding.SectionK.WindingGap.Lattice.solve_sound_with
