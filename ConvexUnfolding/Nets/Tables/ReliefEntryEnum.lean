module
public import ConvexUnfolding.Util.FastTable
public import ConvexUnfolding.Nets.Tables.ReliefEntryRowSpec

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Cheaper evaluation of the winding enumerations

`checkF` and `runF` compute the same Booleans as the branch enumerations `check` (behind
`compressedCheck`) and `runFast` (behind `fastRangeCheck`). The pruning bounds of every level are
computed once, integer comparisons go through `Nat.ble` on the constructors, and the enumerated
points are reached by adding the column instead of multiplying it. `quickF` and `fastF` are the
corresponding versions of `Modular.quickVerify` and `Lattice.fastRangeCheck`.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.WindingGap.Enum
open Lattice

/-- `decide (a ≤ b)` by cases on the constructors. -/
def leB : Int → Int → Bool
  | .ofNat a,.ofNat b => Nat.ble a b
  | .ofNat _,.negSucc _ => false
  | .negSucc _,.ofNat _ => true
  | .negSucc a,.negSucc b => Nat.ble b a

def ltB (a b : Int) : Bool := !(leB b a)

theorem leB_eq (a b : Int) : leB a b=decide (a≤b) := by
  cases a <;> cases b <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [leB,Nat.ble_eq,decide_eq_true_eq,Int.negSucc_eq,Int.ofNat_eq_natCast,Bool.false_eq_true,
      false_iff,true_iff] <;> omega

theorem ltB_eq (a b : Int) : ltB a b=decide (a<b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [ltB,leB_eq,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

/-- Evaluate `f` at `n` consecutive points `q, q+v, q+2v, …`. -/
def loopG (f : Pair → Bool) (sl off : Int) : Pair → Nat → Bool
  | _,0 => true
  | q,n+1 => f q && loopG f sl off (q.1+sl,q.2+off) n

theorem loopG_eq (f : Pair → Bool) (sl off : Int) (n : Nat) (q : Pair) :
    loopG f sl off q n=(List.range n).all (fun j => f (q.1+(j:Int)*sl,q.2+(j:Int)*off)) := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [loopG,ih,List.range_succ_eq_map,List.all_cons,List.all_map]
    have h0 : (q.1+((0:Nat):Int)*sl,q.2+((0:Nat):Int)*off)=q := by
      simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero]
    have hs : (fun j : Nat => f ((q.1+sl,q.2+off).1+(j:Int)*sl,(q.1+sl,q.2+off).2+(j:Int)*off))=
        ((fun j : Nat => f (q.1+(j:Int)*sl,q.2+(j:Int)*off))∘Nat.succ) := by
      funext j
      simp only [Function.comp_apply,Nat.succ_eq_add_one,Int.natCast_add,Int.natCast_one,Int.add_mul,
        Int.one_mul]
      congr 1
      apply Prod.ext <;> dsimp only <;> omega
    rw [h0,hs]

/-! ### The compressed branch check -/

/-- Pruning data of one level: the column and its two thresholds. -/
structure Lv where
  g : Generator
  r1 : Int
  k1 : Int
  nr1 : Int
  nk1 : Int

def levels (e : Int) : List Generator → List Lv
  | [] => []
  | g::gs =>
    let R := radius (g::gs)
    let k := R.1+R.2+e
    ⟨g,R.1,k,-R.1,-k⟩::levels e gs

def pruneF (L : Lv) (p : Pair) : Bool :=
  let s := p.1+p.2
  (leB L.r1 p.1 && ltB L.k1 s) || (leB p.1 L.nr1 && ltB s L.nk1)

theorem pruneF_eq (g : Generator) (R : Pair) (e : Int) (p : Pair) :
    pruneF ⟨g,R.1,R.1+R.2+e,-R.1,-(R.1+R.2+e)⟩ p=prune p R e := by
  apply Bool.eq_iff_iff.mpr
  simp only [pruneF,prune,leB_eq,ltB_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  omega

def checkF (e : Int) : List Lv → Pair → Bool
  | [],p => leaf p e
  | L::Ls,p =>
    pruneF L p ||
    loopG (fun q => checkF e Ls q) L.g.slope L.g.offset
      (p.1-(L.g.bound:Int)*L.g.slope,p.2-(L.g.bound:Int)*L.g.offset) (2*L.g.bound+1)

theorem checkF_eq (e : Int) (gs : List Generator) (p : Pair) : checkF e (levels e gs) p=check gs p e := by
  induction gs generalizing p with
  | nil => rfl
  | cons g gs ih =>
    have pt (j : Nat) : (p.1-(g.bound:Int)*g.slope+(j:Int)*g.slope,p.2-(g.bound:Int)*g.offset+(j:Int)*g.offset)=
        shift p g ((j:Int)-(g.bound:Int)) := by
      simp only [shift,Int.sub_mul]
      apply Prod.ext <;> dsimp only <;> omega
    simp only [levels,checkF,check,loopG_eq,ih,pruneF_eq,pt]

def checkEndF (gs : List Generator) (p : Pair) (e : Int) : Bool :=
  match gs with
  | [] => leaf p e
  | _::_ => prune p (radius gs) e || checkF e (levels e (orderedColumns gs)) p

def quickF : List Modular.Hint → List Generator → Pair → Int → Bool
  | [],gs,p,e => checkEndF gs p e
  | (i,n)::hint,gs,p,e =>
    let m := mag ((FastTable.ag gs (i)).getD default).slope
    let cols := gs.map (Modular.column n m)
    let q := Modular.base n m p
    decide (0<n ∧ 0<m) && Modular.fits m cols q (n*e) && quickF hint cols q (n*e)

theorem quickF_eq (hs : List Modular.Hint) (gs : List Generator) (p : Pair) (e : Int) :
    quickF hs gs p e=Modular.quickVerify hs gs p e := by
  induction hs generalizing gs p e with
  | nil =>
    cases gs with
    | nil => rfl
    | cons g gs => simp only [quickF,checkEndF,Modular.quickVerify,Modular.checkEnd,compressedCheck,checkF_eq]
  | cons h hs ih =>
    rcases h with ⟨i,n⟩
    simp only [quickF,Modular.quickVerify,ih]

/-! ### The suffix-range enumeration -/

/-- One range column with its four pruning thresholds. -/
structure LvR where
  c : RangeColumn
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int

def levelsR (e : Int) : List (RangeColumn × Limits) → List LvR
  | [] => []
  | (c,b)::cs => ⟨c,-b.loSlope,e-b.loOne,-b.hiSlope,-e-b.hiOne⟩::levelsR e cs

def insideF (L : LvR) (p : Pair) : Bool :=
  let s := p.1+p.2
  (leB L.a1 p.1 && ltB L.a2 s) || (leB p.1 L.a3 && ltB s L.a4)

theorem insideF_eq (c : RangeColumn) (b : Limits) (e : Int) (p : Pair) :
    insideF ⟨c,-b.loSlope,e-b.loOne,-b.hiSlope,-e-b.hiOne⟩ p=insideLimit p b e := by
  apply Bool.eq_iff_iff.mpr
  simp only [insideF,insideLimit,leB_eq,ltB_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  omega

def runF (e : Int) : List LvR → Pair → Bool
  | [],p => leaf p e
  | L::Ls,p =>
    let c := L.c
    if insideF L p then true else
    if ltB c.hi c.lo then true else
    if c.lo=c.hi then runF e Ls (p.1+c.lo*c.slope,p.2+c.lo*c.offset) else
    if c.slope=0 ∧ c.offset=0 then runF e Ls p else
    loopG (fun q => runF e Ls q) c.slope c.offset (p.1+c.lo*c.slope,p.2+c.lo*c.offset) (c.hi-c.lo+1).toNat

theorem runF_eq (e : Int) (l : List (RangeColumn × Limits)) (p : Pair) :
    runF e (levelsR e l) p=runFast p e l := by
  induction l generalizing p with
  | nil => rfl
  | cons cb l ih =>
    rcases cb with ⟨c,b⟩
    have pt (j : Nat) : (p.1+c.lo*c.slope+(j:Int)*c.slope,p.2+c.lo*c.offset+(j:Int)*c.offset)=
        (p.1+(c.lo+(j:Int))*c.slope,p.2+(c.lo+(j:Int))*c.offset) := by
      simp only [Int.add_mul]
      apply Prod.ext <;> dsimp only <;> omega
    simp only [levelsR,runF,runFast,ih,insideF_eq,ltB_eq,decide_eq_true_eq,loopG_eq,pt]

def fastF (p : Pair) (e : Int) (cs : List RangeColumn) :=
  cs.any (fun c => decide (c.hi<c.lo)) || runF e (levelsR e (prepare cs).2) p

theorem fastF_eq : fastF=fastRangeCheck := by
  funext p e cs
  simp only [fastF,fastRangeCheck,rangeStepCheck,runF_eq]

end ConvexUnfolding.SectionK.WindingGap.Enum
