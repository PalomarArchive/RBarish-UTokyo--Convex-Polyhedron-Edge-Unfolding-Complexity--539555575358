module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefModularGap

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Integer coordinates of winding combinations

An integer change of basis replaces the winding counts by linear forms.
The reconstruction test checks both coordinates of every actual column.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Lattice

def total : Nat → (Nat → Int) → Int
  | 0,_ => 0
  | n+1,f => total n f+f n

theorem total_head (n : Nat) (f : Nat → Int) : total (n+1) f=f 0+total n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => unfold total; rw [ih]; dsimp only; omega

theorem total_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i<n → f i=g i) : total n f=total n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih (fun i hi => h i (by omega)),h n (by omega)]

theorem total_zero (n : Nat) : total n (fun _ => 0)=0 := by induction n <;> simp [total, *]
theorem total_add (n : Nat) (f g : Nat → Int) : total n (fun i => f i+g i)=total n f+total n g := by
  induction n <;> simp only [total, *] <;> omega
theorem total_sub (n : Nat) (f g : Nat → Int) : total n (fun i => f i-g i)=total n f-total n g := by
  induction n <;> simp only [total, *] <;> omega
theorem total_scale (n : Nat) (a : Int) (f : Nat → Int) : total n (fun i => a*f i)=a*total n f := by
  induction n <;> simp [total,Int.mul_add, *]
theorem transpose (n m : Nat) (f : Nat → Nat → Int) :
    total n (fun i => total m (f i))=total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp only [total,total_zero]
  | succ n ih => simp only [total,total_add,ih]

def gen (gs : List Generator) (i : Nat) := gs[i]?.getD default
def Bounded (gs : List Generator) (k : Nat → Int) :=
  ∀ i, i<gs.length → -(gen gs i).bound≤k i ∧ k i≤(gen gs i).bound

theorem realize {gs p r} (h : Reach gs p r) :
    ∃ k : Nat → Int, Bounded gs k ∧
      r.1=p.1+total gs.length (fun i => k i*(gen gs i).slope) ∧
      r.2=p.2+total gs.length (fun i => k i*(gen gs i).offset) := by
  induction h with
  | nil p => exact ⟨fun _ => 0,fun _ h => False.elim (by simp at h),by simp [total],by simp [total]⟩
  | @cons g gs p r a lo hi hr ih =>
    obtain ⟨k,hk,hx,hy⟩ := ih
    let K : Nat → Int := fun | 0 => a | i+1 => k i
    refine ⟨K,?_,?_,?_⟩
    · intro i h; cases i with
      | zero => exact ⟨lo,hi⟩
      | succ i => exact hk i (by simpa using h)
    · simp only [List.length_cons,total_head,gen,K,List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
      dsimp only [shift,gen] at hx
      omega
    · simp only [List.length_cons,total_head,gen,K,List.getElem?_cons_zero,Option.getD_some,List.getElem?_cons_succ]
      dsimp only [shift,gen] at hy
      omega

structure Axis where
  forward : Array Int
  inverse : Array Int
deriving Inhabited

def coeff (xs : Array Int) (i : Nat) := (FastTable.ag xs (i)).getD 0

def axisValue (n : Nat) (ax : Axis) (f : Nat → Int) :=
  total n (fun i => coeff ax.forward i * f i)

def transformed (n : Nat) (ax : Axis) (k : Nat → Int) :=
  total n (fun i => coeff ax.inverse i * k i)

def axisAt (axes : Array Axis) (i : Nat) := axes[i]?.getD default

def reconstruct (axes : Array Axis) (n : Nat) (f : Nat → Int) : Bool :=
  (List.range n).all fun j => decide (f j=total axes.size (fun i => coeff (axisAt axes i).inverse j * axisValue n (axisAt axes i) f))

theorem reconstruction (axes : Array Axis) (n : Nat) (f k : Nat → Int) (ok : reconstruct axes n f=true) :
    total n (fun j => k j*f j)=total axes.size (fun i => transformed n (axisAt axes i) k * axisValue n (axisAt axes i) f) := by
  let a i j := k j*(coeff (axisAt axes i).inverse j*axisValue n (axisAt axes i) f)
  calc
    _=total n (fun j => total axes.size (fun i => a i j)) := by
      apply total_congr; intro j hj
      have e := of_decide_eq_true (List.all_eq_true.mp ok j (List.mem_range.mpr hj))
      exact (congrArg (fun t => k j*t) e).trans (total_scale _ _ _).symm
    _=total axes.size (fun i => total n (a i)) := transpose n _ _
    _=_ := by
      apply total_congr; intro i _
      calc
        _=total n (fun j => axisValue n (axisAt axes i) f * (coeff (axisAt axes i).inverse j * k j)) := by
          apply total_congr; intro _ _; dsimp only [a]; grind only
        _=_ := (total_scale ..).trans (Int.mul_comm ..)

#print axioms reconstruction
end ConvexUnfolding.SectionK.WindingGap.Lattice
