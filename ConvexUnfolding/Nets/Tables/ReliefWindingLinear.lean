module
public import ConvexUnfolding.Nets.Tables.ReliefWindingRecordSound
public import ConvexUnfolding.Nets.Tables.ReliefWindingCounts

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Combining the four basis projections with bounded winding coefficients
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext

theorem projected_congr (h k : Nat → Rat) (eq : ∀ b, b<4 → h b=k b) : projected h=projected k := by
  dsimp only [projected]
  rw [eq 0 (by decide),eq 1 (by decide),eq 2 (by decide),eq 3 (by decide)]

theorem projected_add (h k : Nat → Rat) : projected (fun i => h i+k i)=add2 (projected h) (projected k) := by
  apply Prod.ext <;> dsimp only [projected,add2] <;> simp only [Rat.div_def] <;> grind

theorem projected_scale (x : Rat) (h : Nat → Rat) :
    projected (fun i => x*h i)=scale2 x (projected h) := by
  apply Prod.ext <;> dsimp only [projected,scale2] <;> simp only [Rat.div_def] <;> grind

theorem projected_neg (h : Nat → Rat) : projected (fun i => -h i)=scale2 (-1) (projected h) := by
  exact (projected_congr _ _ (fun i _ => by grind)).trans (projected_scale _ _)

theorem psum_range (n : Nat) (h : Nat → Rat) : psum n h=((List.range n).map h).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [psum_succ,ih,List.range_succ,List.map_append,List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Rat.add_zero]

theorem filter_sum (xs : List Nat) (p : Nat → Bool) (h : Nat → Rat)
    (off : ∀ i∈xs, p i=false → h i=0) :
    (xs.map h).sum=((xs.filter p).map h).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have rest := ih (fun i hi => off i (List.mem_cons_of_mem x hi))
    cases ok : p x <;> simp only [List.filter_cons,ok,if_true,if_false,Bool.false_eq_true,List.map_cons,List.sum_cons,rest]
    rw [off x List.mem_cons_self ok,Rat.zero_add]

theorem projected_list (xs : List Nat) (F : Nat → Nat → Rat) (k : Nat → Int) :
    projected (fun b => (xs.map fun i => (k i:Rat)*F i b).sum)=
      ((xs.map fun i => (k i:Rat)*(projected (F i)).1).sum,
       (xs.map fun i => (k i:Rat)*(projected (F i)).2).sum) := by
  induction xs with
  | nil =>
    apply Prod.ext <;> dsimp [projected] <;> simp only [Rat.div_def] <;> grind
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [projected_add,projected_scale,ih]; rfl

def generatorField (dir pt : Q2) (i b : Nat) := killProjection dir pt (generator i b)

theorem record_of_basis (j f c l g d : Nat) (pt dir : Q2) (k : Nat → Int) (h : Nat → Rat)
    (off : ∀ i, i<29 → i∉termsOn j l → k i=0)
    (eq : ∀ b, b<4 → h b=det2 dir (sub2 (atPoint j f c b pt) (atPoint l g d b pt))+
      psum 29 (fun i => (k i:Rat)*generatorField dir pt i b)) :
    projected h=recordValue j f c l g d pt dir k := by
  let xs := termsOn j l
  let A := fun b => det2 dir (sub2 (atPoint j f c b pt) (atPoint l g d b pt))
  let F := generatorField dir pt
  have restrict (b : Nat) : psum 29 (fun i => (k i:Rat)*F i b)=(xs.map fun i => (k i:Rat)*F i b).sum := by
    rw [psum_range]; apply filter_sum
    intro i hi no
    have out : i∉termsOn j l := fun hh => by
      have ht := (List.mem_filter.mp hh).2
      rw [no] at ht; cases ht
    rw [off i (List.mem_range.mp hi) out]; grind
  have E := projected_congr h (fun b => A b+(xs.map fun i => (k i:Rat)*F i b).sum)
    (fun b hb => (eq b hb).trans (congrArg (A b+·) (restrict b)))
  rw [E,projected_add,projected_list,record_value_components]
  rfl

#print axioms record_of_basis
end ConvexUnfolding.SectionK.ReliefPackets.Winding
