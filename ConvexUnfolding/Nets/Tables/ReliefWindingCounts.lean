module
public import ConvexUnfolding.Nets.Tables.ReliefCoarseSupport
public import ConvexUnfolding.Nets.Heights.Quadratic

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Signed coefficients of a decoded hinge walk
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ReliefWalk

def signOf (x : Edge) (i : Nat) : Int :=
  (if x∈positive i then 1 else 0)-(if x∈negative i then 1 else 0)

def coefficient (es : List Edge) (i : Nat) := signedCount es (positive i) (negative i)

theorem coefficient_cons (x : Edge) (es : List Edge) (i : Nat) :
    coefficient (x::es) i=signOf x i+coefficient es i := by
  by_cases hp : x∈positive i <;> by_cases hn : x∈negative i <;>
    simp [coefficient,signedCount,countWithin,signOf,hp,hn,List.filter_cons] <;> omega

theorem coefficient_nil (i : Nat) : coefficient [] i=0 := rfl

theorem sign_flip (x : Edge) (i : Nat) : signOf (flip x) i= -signOf x i := by
  unfold signOf
  simp only [negative_iff]
  change (if flip x∈positive i then 1 else 0)-(if x∈positive i then 1 else 0)=_
  omega

theorem coefficient_append (xs ys : List Edge) (i : Nat) :
    coefficient (xs++ys) i=coefficient xs i+coefficient ys i := by
  induction xs with
  | nil => simp [coefficient_nil]
  | cons x xs ih => rw [List.cons_append,coefficient_cons,ih,coefficient_cons]; omega

theorem coefficient_reverse (xs ys : List Edge) (i : Nat) :
    coefficient (ys.map flip++xs) i=coefficient xs i-coefficient ys i := by
  rw [coefficient_append]
  suffices h : coefficient (ys.map flip) i= -coefficient ys i by omega
  induction ys with
  | nil => simp [coefficient_nil]
  | cons y ys ih => rw [List.map_cons,coefficient_cons,ih,sign_flip,coefficient_cons]; omega

theorem coefficient_bound (es : List Edge) (h : es.Nodup) (i : Nat) (hi : i<29) :
    let n : Int := ((turnBound[i]?.getD 0 : Nat):Int);
    -n≤coefficient es i ∧ coefficient es i≤n := by
  apply signedCount_bound _ _ _ h
  · exact Nat.le_of_eq (positive_size _ hi)
  · simpa only [negative,List.length_map] using Nat.le_of_eq (positive_size _ hi)

def killProjection (d p : Q2) (a : Rat × Q2) := det2 d (HGT.killing a.1 a.2 p)

theorem kill_add (d p : Q2) (a b : Rat × Q2) :
    killProjection d p (addTriple a b)=killProjection d p a+killProjection d p b := by
  dsimp [killProjection,addTriple,det2,HGT.killing,add2,scale2,J2]; grind

theorem kill_sub (d p : Q2) (a b : Rat × Q2) :
    killProjection d p (subTriple a b)=killProjection d p a-killProjection d p b := by
  dsimp [killProjection,subTriple,det2,HGT.killing,sub2,add2,scale2,J2]; grind

theorem kill_neg (d p : Q2) (a : Rat × Q2) :
    killProjection d p (negTriple a)= -killProjection d p a := by
  dsimp [killProjection,negTriple,det2,HGT.killing,add2,scale2,J2]; grind

theorem kill_zero (d p : Q2) : killProjection d p tripleZero=0 := by
  dsimp [killProjection,tripleZero,det2,HGT.killing,add2,scale2,J2]; grind

private theorem indicator (d p : Q2) (b : Nat) (x : Edge) :
    psum 29 (fun i => (if x∈positive i then (1:Rat) else 0)*killProjection d p (generator i b))=
    match positiveIndex x.1 x.2 with
    | none => 0
    | some i => killProjection d p (generator i b) := by
  cases h : positiveIndex x.1 x.2 with
  | none =>
    apply psum_zero'
    intro i hi
    have hm : x∉positive i := by
      intro hx
      have eq := (pos_index_iff x.1 x.2 i).mpr ⟨hi,hx⟩
      rw [h] at eq; cases eq
    simp [hm,Rat.zero_mul]
  | some j =>
    have he := (pos_index_iff _ _ _).mp h
    rw [psum_eq_single 29 j _ he.1]
    · simp [he.2,Rat.one_mul]
    · intro i hi hij
      have hm : x∉positive i := fun hx => hij ((support_unique i j hi he.1 x hx).1 he.2)
      simp [hm,Rat.zero_mul]

theorem correction_projection (d p : Q2) (b : Nat) (x : Edge) :
    killProjection d p (correction x.1 x.2 b)=
      psum 29 (fun i => (signOf x i:Rat)*killProjection d p (generator i b)) := by
  let A := fun (y : Edge) i => (if y∈positive i then (1:Rat) else 0)*killProjection d p (generator i b)
  have split (i : Nat) : (signOf x i:Rat)*killProjection d p (generator i b)=A x i + (-1)*A (flip x) i := by
    by_cases hp : x∈positive i <;> by_cases hn : flip x∈positive i <;>
      simp [A,signOf,negative_iff,hp,hn] <;> grind
  rw [psum_add' 29 (A x) (fun i => (-1)*A (flip x) i) _ split,psum_mul]
  dsimp only [A]
  rw [indicator,indicator]
  unfold correction
  cases h : positiveIndex x.1 x.2 with
  | some i =>
    have hn := index_negative_none _ _ _ h
    simp only [ReliefWalk.flip,hn,Rat.mul_zero,Rat.add_zero]
  | none =>
    cases hn : positiveIndex x.2 x.1 with
    | some i => simp only [ReliefWalk.flip,hn,kill_neg]; grind
    | none => simp only [ReliefWalk.flip,hn,kill_zero]; grind

theorem telescope_coefficients {R r q es} (h : Trail R r q es) (d p : Q2) (b : Nat) (F : Nat → Rat)
    (step : ∀ u v, R u v → F v=F u+killProjection d p (correction u v b)) :
    F q=F r+psum 29 (fun i => (coefficient es i:Rat)*killProjection d p (generator i b)) := by
  induction h with
  | start =>
    rw [psum_zero' 29 _ (fun i _ => by rw [coefficient_nil]; grind)]; grind
  | @step u v es h he hf ih =>
    rw [step _ _ he,ih,correction_projection d p b (u,v)]
    rw [psum_add' 29 (fun i => (signOf (u,v) i:Rat)*killProjection d p (generator i b))
      (fun i => (coefficient es i:Rat)*killProjection d p (generator i b))
      (fun i => (coefficient ((u,v)::es) i:Rat)*killProjection d p (generator i b))
      (fun i => by rw [coefficient_cons,Rat.intCast_add]; grind)]
    grind

#print axioms telescope_coefficients
end ConvexUnfolding.SectionK.ReliefPackets.Winding
