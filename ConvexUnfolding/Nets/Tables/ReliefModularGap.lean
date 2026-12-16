module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefCoarseCompression

/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Modular reduction of bounded winding projections

If all centered slope residues, including their winding bounds, leave room
for the entire offset, every nonzero quotient gives strict separation for
every positive integer target. The zero quotient has exactly the reduced
slope and offset. One step applies this argument to the full set of
winding generators.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Modular

def quotient (a m : Int) := (a+m/2)/m
def rem (a m : Int) := a-m*quotient a m

def base (n m : Int) (p : Pair) : Pair := (rem (n*p.1) m,n*p.2)
def column (n m : Int) (g : Generator) : Generator :=
  ⟨rem (n*g.slope) m,n*g.offset,g.bound⟩

private theorem transfer {p r : Pair} {gs : List Generator} (h : Reach gs p r) (n m : Int) :
    ∀ u : Pair, ∀ j : Int, n*p.1=u.1+m*j → n*p.2=u.2 →
    ∃ z d, Reach (gs.map (column n m)) u z ∧ n*r.1=z.1+m*d ∧ n*r.2=z.2 := by
  induction h with
  | nil p =>
    intro u j h1 h2
    exact ⟨u,j,.nil _,h1,h2⟩
  | @cons g gs p r k lo hi h ih =>
    intro u j h1 h2
    obtain ⟨z,d,hz,e1,e2⟩ := ih (shift u (column n m g) k) (j+k*quotient (n*g.slope) m)
      (by dsimp only [shift,column,rem]; grind only) (by dsimp only [shift,column]; grind only)
    exact ⟨z,d,.cons k lo hi hz,e1,e2⟩

private theorem mag_bounds (x : Int) : -mag x≤x ∧ x≤mag x := by
  unfold mag; split <;> omega

def fits (m : Int) (gs : List Generator) (p : Pair) (e : Int) :=
  decide (mag p.1+(radius gs).1+mag p.2+(radius gs).2+e<m)

theorem step_sound {n m e t : Int} (hn : 0<n) (hm : 0<m) (ht : 1≤t) (he : 0≤e)
    {gs p r} (h : Reach gs p r)
    (ok : fits m (gs.map (column n m)) (base n m p) (n*e)=true)
    (next : ∀ z, Reach (gs.map (column n m)) (base n m p) z → separated (n*e) (z.1*t+z.2)) :
    separated e (r.1*t+r.2) := by
  let q := base n m p
  let cols := gs.map (column n m)
  obtain ⟨z,d,hz,e1,e2⟩ := transfer h n m q (quotient (n*p.1) m) (by dsimp [q,base,rem]; grind only) rfl
  have bounds := reach_bounds hz
  change q.1-(radius cols).1≤z.1 ∧ z.1≤q.1+(radius cols).1 ∧ q.2-(radius cols).2≤z.2 ∧ z.2≤q.2+(radius cols).2 at bounds
  have fit : mag q.1+(radius cols).1+mag q.2+(radius cols).2+n*e<m := of_decide_eq_true ok
  have first := mag_bounds q.1
  have second := mag_bounds q.2
  have size (v w : Int) (eqn : n*(r.1*t+r.2)=v*t+w) (sep : separated (n*e) (v*t+w)) : separated e (r.1*t+r.2) := by
    unfold separated at sep ⊢
    rw [←eqn] at sep
    rw [←Int.mul_neg] at sep
    exact sep.imp (fun h => (Int.mul_lt_mul_left hn).mp h) (fun h => (Int.mul_lt_mul_left hn).mp h)
  have hE := Int.mul_nonneg (Int.le_of_lt hn) he
  have eqn : n*(r.1*t+r.2)=(z.1+m*d)*t+z.2 := by grind only
  apply size _ _ eqn
  rcases Int.lt_trichotomy d 0 with hd|hd|hd
  · have neg := Int.mul_le_mul_of_nonneg_left (show d≤ -1 by omega) (Int.le_of_lt hm)
    have hsign : z.1+m*d<0 := by
      have zpos : 0≤mag q.2+(radius cols).2 := by omega
      omega
    have mul := Int.mul_le_mul_of_nonpos_right ht (Int.le_of_lt hsign)
    simp only [Int.one_mul,Int.mul_comm t] at mul
    left; omega
  · rw [hd,Int.mul_zero,Int.add_zero]; exact next z hz
  · have pos := Int.mul_le_mul_of_nonneg_left (show 1≤d by omega) (Int.le_of_lt hm)
    have hsign : 0<z.1+m*d := by
      have zpos : 0≤mag q.2+(radius cols).2 := by omega
      omega
    have mul := Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt hsign)
    simp only [Int.mul_one] at mul
    right; omega
abbrev Hint := Nat × Nat

def verify : List Hint → List Generator → Pair → Int → Bool
  | [],gs,p,e => compressedCheck gs p e
  | (i,n)::hint,gs,p,e =>
    let m := mag ((FastTable.ag gs (i)).getD default).slope
    let cols := gs.map (column n m)
    let q := base n m p
    decide (0<n ∧ 0<m) && fits m cols q (n*e) && verify hint cols q (n*e)

theorem verify_sound (hints : List Hint) (gs : List Generator) (p r : Pair) (e t : Int)
    (he : 0≤e) (ht : 1≤t) (h : Reach gs p r) (pass : verify hints gs p e=true) : separated e (r.1*t+r.2) := by
  induction hints generalizing gs p r e with
  | nil =>
    exact check_sound _ _ _ _ _ ht (h.compress.permute (WindingSort.kernelSort_perm _ _).symm) pass
  | cons hint hints ih =>
    rcases hint with ⟨i,n⟩
    simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at pass
    have hn : 0<(n:Int) := by exact_mod_cast pass.1.1.1
    exact step_sound hn pass.1.1.2 ht he h pass.1.2
      (fun z hz => ih _ _ z _ (Int.mul_nonneg (Int.le_of_lt hn) he) hz pass.2)

#print axioms verify_sound
end ConvexUnfolding.SectionK.WindingGap.Modular
