module
public import ConvexUnfolding.Nets.Tables.ReliefCoarsePotentialData
public import ConvexUnfolding.Nets.Tables.ReliefCoarseWalk

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Sparse supports of the exact residual rotations and translations
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionK.ReliefWalk
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

def positive : Nat → List Edge
  | 0 => [(10919,10920)]
  | 1 => [(10924,10925)]
  | 2 => [(11066,11067)]
  | 3 => [(11069,11206)]
  | 4 => [(11085,11084),(11098,11103),(11148,11149),(11172,11178),(11174,11183),(11186,11177),(11203,11178),(11203,11179)]
  | 5 => [(6502,5952)]
  | 6 => [(5953,5967),(5953,5957)]
  | 7 => [(6366,6091)]
  | 8 => [(7056,7055),(7071,7070),(7110,7108),(7119,7109)]
  | 9 => [(7750,7764),(7750,7754)]
  | 10 => [(8166,8167),(8181,8182),(8219,8221),(8220,8230)]
  | 11 => [(8308,8335),(8310,8311),(8324,8325),(8343,8341),(8353,8346),(8353,8354),(8399,8398)]
  | 12 => [(8853,8852),(8868,8867),(8907,8905),(8916,8906)]
  | 13 => [(2360,2496)]
  | 14 => [(2914,2915),(2921,2918),(3031,2968),(2969,2968)]
  | 15 => [(3045,3183)]
  | 16 => [(3457,3320)]
  | 17 => [(4162,4163),(4169,4166),(4279,4216),(4217,4216)]
  | 18 => [(4303,4309),(4319,4332),(4321,4329),(4394,4333),(4338,4337),(4423,4337),(4372,4370),(4383,4382),(4401,4400),(4401,4427),(4409,4410),(4409,4430)]
  | 19 => [(4845,4849),(4852,4855)]
  | 20 => [(5254,5117)]
  | 21 => [(9687,9686),(9717,9718),(9725,9730)]
  | 22 => [(9963,9964),(9978,9979),(10016,10018),(10017,10027)]
  | 23 => [(10373,10380),(10373,10377),(10382,10387),(10421,10423)]
  | 24 => [(10512,10513),(10527,10528),(10565,10567),(10566,10576)]
  | 25 => [(736,702),(717,718),(725,726),(744,742),(753,752),(822,752),(800,799)]
  | 26 => [(974,978),(988,993),(1030,1037),(1030,1040),(1044,1039),(1099,1040),(1099,1041)]
  | 27 => [(1388,1395),(1388,1392),(1397,1402),(1436,1438)]
  | 28 => [(1523,1537),(1523,1527)]
  | _ => []

def negative (t : Nat) := (positive t).map flip

theorem positive_size (i : Nat) (hi : i<29) : (positive i).length=turnBound[i]?.getD 0 := by
  have h : (List.range 29).all (fun t => (positive t).length==turnBound[t]?.getD 0)=true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def tripleZero : Rat × Q2 := (0,(0,0))
def addTriple (u v : Rat × Q2) := (u.1+v.1,add2 u.2 v.2)
def subTriple (u v : Rat × Q2) := (u.1-v.1,sub2 u.2 v.2)
def negTriple (u : Rat × Q2) := (-u.1,scale2 (-1) u.2)
def change (x y p : Q2) : Rat × Q2 :=
  let w := det2 x y/2
  (-w,add2 (sub2 (SectionI.HGT.strain x p) (SectionI.HGT.strain y p)) (scale2 w (J2 p)))

def positiveIndex (a b : Nat) := (List.range 29).find? (fun t => decide ((a,b)∈positive t))
def correction (a b k : Nat) : Rat × Q2 :=
  match positiveIndex a b with
  | some n => generator n k
  | none => match positiveIndex b a with
    | some n => negTriple (generator n k)
    | none => tripleZero

def localCheck (j f l g a b : Nat) : Bool :=
  let X := placedPoint j a
  let Y := placedPoint j b
  let s := 1797*j+f
  let t := 1797*l+g
  let o := positiveIndex s t
  let n := positiveIndex t s
  let cv := fun k => correction s t k
  (o.isNone || n.isNone) && decide (X=placedPoint l a ∧ Y=placedPoint l b) &&
  (List.range 4).all (fun k =>
    let base := subTriple (potential l g k) (potential j f k)
    let goal := addTriple base (cv k)
    decide (change (slope j f k) (slope l g k) X=goal ∧
      change (slope j f k) (slope l g k) Y=goal))

def placedEdge (x j : Nat) :=
  let t := I0 x
  let e := E0 x
  if isPortB e then true else
  if t.1<561 ∧ t.2<561 then if j=6 then localCheck 6 t.1 6 t.2 e.1 e.2 else true
  else if 561≤t.1 ∧ 561≤t.2 then if j<6 then localCheck j t.1 j t.2 e.1 e.2 else true
  else if e=rimEdge j ∧ j<6 then localCheck 6 t.1 j t.2 e.1 e.2 else true

end ConvexUnfolding.SectionK.ReliefPackets.Winding
