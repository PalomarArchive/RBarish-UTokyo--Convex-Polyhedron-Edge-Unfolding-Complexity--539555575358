module
public import ConvexUnfolding.Nets.Tables.ReliefLatticeRanges
public import ConvexUnfolding.Nets.Tables.ReliefLatticeBoxTotals

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Exact lattice check for the integer winding contact record
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

def axisRange (pivot : Nat) (gs : List Generator) (p : Pair) (e : Int) (ax : Axis) : RangeColumn :=
  let x := (gen gs pivot).slope
  let c := if x<0 then -coeff ax.inverse pivot else coeff ax.inverse pivot
  let I := interval (mag x) c gs p e ax
  ⟨I.1,I.2,axisValue gs.length ax (fun j => (gen gs j).slope),
    axisValue gs.length ax (fun j => (gen gs j).offset)⟩

def columns (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p : Pair) (e : Int) :=
  (List.range axes.size).map (fun i => axisRange pivot gs p e (axisAt axes i))

private theorem at_column (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p : Pair) (e : Int)
    (i : Nat) (hi : i<axes.size) :
    ((columns axes pivot gs p e)[i]?.getD default)=axisRange pivot gs p e (axisAt axes i) := by
  simp [columns,hi]

def solve (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p : Pair) (e : Int) : Bool :=
  decide (0<mag (gen gs pivot).slope) && reconstruct axes gs.length (fun i => (gen gs i).slope) &&
    reconstruct axes gs.length (fun i => (gen gs i).offset) && rangeCheck p e (columns axes pivot gs p e)

theorem solve_sound (axes : Array Axis) (pivot : Nat) (gs : List Generator) (p r : Pair) (e t : Int)
    (he : 0≤e) (ht : 1≤t) (hr : Reach gs p r) (pass : solve axes pivot gs p e=true) :
    separated e (r.1*t+r.2) := by
  simp only [solve,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨k,hk,eh,ev⟩ := realize hr
  let z := fun i => transformed gs.length (axisAt axes i) k
  let cs := columns axes pivot gs p e
  let B := upperOffset gs p e
  have len : cs.length=axes.size := by simp [cs,columns]
  by_cases near : -B≤r.1 ∧ r.1≤B
  · have hz : ∀ i, i<cs.length → (cs[i]?.getD default).lo≤z i ∧ z i≤(cs[i]?.getD default).hi := by
      intro i hi
      have bound : i<axes.size := len ▸ hi
      rw [show cs=columns axes pivot gs p e from rfl,at_column _ _ _ _ _ i bound]
      exact coordinate_bounds gs p e _ _ pass.1.1.1 (axisAt axes i) k hk (eh ▸ near)
    have bx := boxValue_totals cs z
    have aa : (boxValue cs z).1=total axes.size (fun i => z i*axisValue gs.length (axisAt axes i) (fun j => (gen gs j).slope)) := by
      rw [bx]; dsimp only; rw [len]
      apply total_congr; intro i hi
      rw [show cs=columns axes pivot gs p e from rfl,at_column _ _ _ _ _ i hi]; rfl
    have bb : (boxValue cs z).2=total axes.size (fun i => z i*axisValue gs.length (axisAt axes i) (fun j => (gen gs j).offset)) := by
      rw [bx]; dsimp only; rw [len]
      apply total_congr; intro i hi
      rw [show cs=columns axes pivot gs p e from rfl,at_column _ _ _ _ _ i hi]; rfl
    rw [reconstruction axes gs.length _ k pass.1.1.2,←aa] at eh
    rw [reconstruction axes gs.length _ k pass.1.2,←bb] at ev
    rw [eh,ev]
    exact range_check_sound p e cs z t ht hz pass.2
  · have hv := linear_limits gs.length k (fun i => (gen gs i).offset) (fun i => (gen gs i).bound) hk
    let b := scalarRadius gs (fun i => (gen gs i).offset)
    change -b≤_ ∧ _≤b at hv
    have v := mag_limits p.2
    change ¬(-(mag p.2+b+e)≤r.1 ∧ r.1≤mag p.2+b+e) at near
    have sumpos : 0≤mag p.2+b := by omega
    by_cases neg : r.1<0
    · have mul := Int.mul_le_mul_of_nonpos_left (Int.le_of_lt neg) ht
      rw [Int.mul_one] at mul
      exact Or.inl (by omega)
    · have mul := Int.mul_le_mul_of_nonneg_left ht (show 0≤r.1 by omega)
      rw [Int.mul_one] at mul
      exact Or.inr (by omega)

#print axioms solve_sound
end ConvexUnfolding.SectionK.WindingGap.Lattice
