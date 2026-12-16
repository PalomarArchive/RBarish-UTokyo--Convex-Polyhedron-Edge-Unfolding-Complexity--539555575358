module
public import Init

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# An integer gap for a bounded list of winding coefficients

A leaf checks the two adjacent integers surrounding the root of an
affine expression. A branch can stop early when every remaining affine
expression lies strictly on one side for every positive target.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap

abbrev Pair := Int × Int

structure Generator where
  slope : Int
  offset : Int
  bound : Nat
deriving DecidableEq, Repr, Inhabited

def shift (p : Pair) (g : Generator) (k : Int) : Pair :=
  (p.1+k*g.slope,p.2+k*g.offset)

inductive Reach : List Generator → Pair → Pair → Prop
  | nil (p : Pair) : Reach [] p p
  | cons {g : Generator} {gs : List Generator} {p r : Pair} (k : Int)
    (lo : -(g.bound:Int)≤k) (hi : k≤(g.bound:Int)) (tail : Reach gs (shift p g k) r) :
    Reach (g::gs) p r

def separated (e a : Int) : Prop := a< -e ∨ e<a

def positiveSlope (a b e : Int) : Bool :=
  if a=0 then decide (b< -e ∨ e<b) else
    let k := (-b)/a
    decide (e<a+b ∨ (a*k+b< -e ∧ e<a*(k+1)+b))

def leaf (p : Pair) (e : Int) : Bool :=
  if p.1<0 then positiveSlope (-p.1) (-p.2) e else positiveSlope p.1 p.2 e

private theorem positive_slope_sound (a b e t : Int) (ha : 0≤a) (ht : 1≤t)
    (h : positiveSlope a b e=true) : separated e (a*t+b) := by
  unfold positiveSlope at h
  split at h
  · rename_i hz
    simpa only [hz,Int.zero_mul,Int.zero_add,separated,decide_eq_true_eq] using h
  · simp only [decide_eq_true_eq] at h
    let k := (-b)/a
    rcases h with h|⟨lo,hi⟩
    · have hb := Int.mul_le_mul_of_nonneg_left ht ha
      simp only [Int.mul_one] at hb
      exact Or.inr (by omega)
    · by_cases small : t≤k
      · have hb := Int.mul_le_mul_of_nonneg_left small ha
        exact Or.inl (by dsimp [k] at hb; omega)
      · have hk : k+1≤t := by omega
        have hb := Int.mul_le_mul_of_nonneg_left hk ha
        exact Or.inr (by dsimp [k] at hb; omega)

theorem leaf_sound (p : Pair) (e t : Int) (ht : 1≤t) (h : leaf p e=true) :
    separated e (p.1*t+p.2) := by
  unfold leaf at h
  split at h
  · have hh := positive_slope_sound _ _ e t (by omega) ht h
    simp only [Int.neg_mul,separated] at hh ⊢
    omega
  · exact positive_slope_sound _ _ _ _ (by omega) ht h

def mag (v : Int) : Int := if v<0 then -v else v

def radius : List Generator → Pair
  | [] => (0,0)
  | g::gs =>
    let rest := radius gs
    ((g.bound:Int)*mag g.slope+rest.1,(g.bound:Int)*mag g.offset+rest.2)

private theorem mul_range {n k : Int} (v : Int) (lo : -n≤k) (hi : k≤n) :
    -(n*mag v)≤k*v ∧ k*v≤n*mag v := by
  unfold mag
  split
  · have hv : 0≤ -v := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right lo hv
    have h2 := Int.mul_le_mul_of_nonneg_right hi hv
    simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at h1 h2 ⊢
    omega
  · have hv : 0≤v := by omega
    have h1 := Int.mul_le_mul_of_nonneg_right lo hv
    have h2 := Int.mul_le_mul_of_nonneg_right hi hv
    simpa only [Int.neg_mul] using And.intro h1 h2

theorem reach_bounds {gs : List Generator} {p r : Pair} (h : Reach gs p r) :
    p.1-(radius gs).1≤r.1 ∧ r.1≤p.1+(radius gs).1 ∧
    p.2-(radius gs).2≤r.2 ∧ r.2≤p.2+(radius gs).2 := by
  induction h with
  | nil p => dsimp only [radius]; omega
  | @cons g gs p r k lo hi ht ih =>
    have ha := mul_range g.slope lo hi
    have hb := mul_range g.offset lo hi
    dsimp only [shift] at ih
    dsimp only [radius]
    omega

def prune (p box : Pair) (e : Int) : Bool :=
  decide ((0≤p.1-box.1 ∧ e<p.1-box.1+(p.2-box.2)) ∨
    (p.1+box.1≤0 ∧ p.1+box.1+(p.2+box.2)< -e))

private theorem prune_sound {gs : List Generator} {p r : Pair} {e t : Int}
    (hr : Reach gs p r) (ht : 1≤t) (ok : prune p (radius gs) e=true) :
    separated e (r.1*t+r.2) := by
  have bounds := reach_bounds hr
  simp only [prune,decide_eq_true_eq] at ok
  rcases ok with ⟨_,_⟩|⟨_,_⟩
  · have h := Int.mul_le_mul_of_nonneg_left ht (show 0≤r.1 by omega)
    simp only [Int.mul_one] at h
    exact Or.inr (by omega)
  · have h := Int.mul_le_mul_of_nonneg_left ht (show 0≤ -r.1 by omega)
    simp only [Int.mul_one,Int.neg_mul] at h
    exact Or.inl (by omega)

def check : List Generator → Pair → Int → Bool
  | [], p, e => leaf p e
  | g::gs, p, e => prune p (radius (g::gs)) e ||
    (List.range (2*g.bound+1)).all (fun j => check gs (shift p g ((j:Int)-(g.bound:Int))) e)

theorem check_sound (gs : List Generator) (p r : Pair) (e t : Int) (ht : 1≤t)
    (hr : Reach gs p r) (hc : check gs p e=true) : separated e (r.1*t+r.2) := by
  induction hr with
  | nil p => exact leaf_sound p e t ht hc
  | @cons g gs p r k lo hi tail ih =>
    simp only [check,Bool.or_eq_true] at hc
    rcases hc with h|h
    · exact prune_sound (.cons k lo hi tail) ht h
    · let j := (k+(g.bound:Int)).toNat
      have hj : j<2*g.bound+1 := by dsimp [j]; omega
      have hk : (j:Int)-(g.bound:Int)=k := by dsimp [j]; omega
      have pass := List.all_eq_true.mp h j (List.mem_range.mpr hj)
      rw [hk] at pass
      exact ih pass

#print axioms check_sound
end ConvexUnfolding.SectionK.WindingGap
