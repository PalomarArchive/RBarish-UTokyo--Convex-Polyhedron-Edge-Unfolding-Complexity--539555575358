module
public import Init.Grind.FieldNormNum
public import Init.Data.Rat.Lemmas
meta import all Lean.Meta.Constructions.SparseCasesOn
meta import Lean.Elab.Command
/-!
# Complexity of weak and strong convex edge unfolding

Copyright (c) 2026 Robert D. Barish. SPDX-License-Identifier: Apache-2.0.

The CUN-v1 input lists rational spatial vertices, triangular supporting facets, and rational
doubled-area certificates. The decoder recomputes hull incidence. A witness selects retained
genuine edges. The weak checker accepts precisely a spanning tree with disjoint developed open
face interiors. The strong checker also requires closed intersections to equal the glued parts.
The six theorems at the end address these exact languages and counts. A positive integer
factor is permitted for each counting reduction, with equality on every input word.
-/
@[expose] public section

namespace Complexity
/-- One cell of the tape contains a blank, a bit, or a separator. -/ inductive Symbol where
  | blank | bit (value : Bool) | sep
  deriving DecidableEq, Repr
/-- A head movement is one cell left, no movement, or one cell right. -/ inductive Move where
  | left | stay | right
  deriving DecidableEq, Repr
/-- Two finite lists describe a tape with implicit blank cells, with the left portion stored nearest cell first and the scanned cell at the head of the right portion. -/ structure Tape where
  left : List Symbol
  right : List Symbol
  deriving DecidableEq, Repr
namespace Tape
/-- Read the scanned symbol, treating an unrepresented cell as blank. -/ def read (t : Tape) : Symbol := t.right.headD .blank
/-- Replace the scanned symbol while leaving the head in place. -/ def write (a : Symbol) (t : Tape) : Tape := { t with right := a :: t.right.drop 1 }
/-- Shift the head in the given direction, including across the boundary of the represented cells. -/ def move (d : Move) (t : Tape) : Tape :=
  match d with
  | .stay => t
  | .left =>
    match t.left with
    | [] => ⟨[], .blank :: t.right⟩
    | a :: rest => ⟨rest, a :: t.right⟩
  | .right =>
    match t.right with
    | [] => ⟨.blank :: t.left, []⟩
    | a :: rest => ⟨a :: t.left, rest⟩
/-- Place the input bits on an otherwise blank tape with the head at the beginning of the word. -/ def ofInput (input : List Bool) : Tape := ⟨[], input.map Symbol.bit⟩
/-- Read the initial consecutive bits of a symbol list, stopping at the first separator, blank, or end. -/ def bits : List Symbol → List Bool
  | .bit b :: rest => b :: bits rest
  | _ => []
/-- Read the output word from the consecutive bits beginning at the current head position. -/ def output (t : Tape) : List Bool := bits t.right
end Tape
/-- An instruction either halts with a Boolean decision or writes a symbol, moves the head, and enters a new state. -/ inductive Instruction (states : Nat) where
  | halt (decision : Bool)
  | step (write : Symbol) (move : Move) (next : Fin states)
  deriving DecidableEq, Repr
/-- A deterministic single-tape machine specifies a finite nonempty state set, a start state, and an instruction for each state and scanned symbol. -/
structure Machine where
  states : Nat
  start : Fin (states + 1)
  code : Fin (states + 1) → Symbol → Instruction (states + 1)
/-- A configuration consists of the current control state and tape of a particular machine. -/ structure Config (M : Machine) where
  state : Fin (M.states + 1)
  tape : Tape
/-- Start the given machine in its designated state with the input word on its tape. -/ def initial (M : Machine) (input : List Bool) : Config M := ⟨M.start, Tape.ofInput input⟩
/-- Execute one instruction and return either a decision and final tape or the next configuration. -/ def step (M : Machine) (c : Config M) : (Bool × Tape) ⊕ Config M :=
  match M.code c.state c.tape.read with
  | .halt b => .inl (b, c.tape)
  | .step a d q => .inr ⟨q, (c.tape.write a).move d⟩
/-- Execute the machine for at most the given instruction budget, returning the decision and tape if it halts. -/ def run (M : Machine) : Nat → Config M → Option (Bool × Tape)
  | 0, _ => none
  | fuel + 1, c =>
    match M.code c.state c.tape.read with
    | .halt b => some (b, c.tape)
    | .step a d q => run M fuel ⟨q, (c.tape.write a).move d⟩
/-- Run a machine on a binary input from its initial configuration with the stated instruction budget. -/ def runInput (M : Machine) (fuel : Nat) (input : List Bool) :
    Option (Bool × Tape) := run M fuel (initial M input)
end Complexity

namespace Complexity.SAT
/-- A Boolean assignment supplies a truth value for every variable indexed by a natural number. -/ abbrev Assignment := Nat → Bool
/-- A literal specifies a variable and whether it appears positively. -/ structure Literal where
  var : Nat
  positive : Bool
deriving DecidableEq, Repr
/-- A clause is a list of literals interpreted as a disjunction. -/ abbrev Clause := List Literal
/-- A conjunctive normal form is a list of clauses interpreted as a conjunction. -/ abbrev CNF := List Clause
/-- Evaluate a literal by looking up its variable and negating the value when the literal is negative. -/ def evalLiteral (a : Assignment) (l : Literal) : Bool :=
  if l.positive then a l.var else !(a l.var)
/-- A clause evaluates to true if at least one literal evaluates to true. -/ def evalClause (a : Assignment) (c : Clause) : Bool := c.any (evalLiteral a)
/-- A formula evaluates to true if every clause evaluates to true. -/ def evalCNF (a : Assignment) (f : CNF) : Bool := f.all (evalClause a)
/-- A formula is satisfiable if some assignment makes every clause true. -/ def Satisfiable (f : CNF) : Prop := ∃ a, evalCNF a f = true
end Complexity.SAT

namespace ConvexUnfolding.RationalArea
/-- A point or vector with three rational coordinates. -/
structure Q3 where
  x : Rat
  y : Rat
  z : Rat
  deriving DecidableEq, Repr
/-- A point or vector with two rational coordinates. -/ structure Q2 where
  x : Rat
  y : Rat
  deriving DecidableEq, Repr
/-- Takes the ordinary dot product of two rational spatial vectors. -/ def dot3 (u v : Q3) : Rat := u.x*v.x + u.y*v.y + u.z*v.z
/-- Gives the squared Euclidean length of a rational spatial vector. -/ def sq3 (v : Q3) : Rat := dot3 v v
/-- Subtracts the second spatial vector from the first coordinate by coordinate. -/ def sub3 (u v : Q3) : Q3 := ⟨u.x-v.x, u.y-v.y, u.z-v.z⟩
/-- Multiplies each coordinate of a spatial vector by the given rational scalar. -/ def scale3 (a : Rat) (v : Q3) : Q3 := ⟨a*v.x, a*v.y, a*v.z⟩
/-- Takes the oriented cross product of two spatial vectors. -/ def cross3 (u v : Q3) : Q3 := ⟨u.y*v.z-u.z*v.y, u.z*v.x-u.x*v.z, u.x*v.y-u.y*v.x⟩
/-- The unit vector along the positive third coordinate axis. -/ def axis3 : Q3 := ⟨0, 0, 1⟩
/-- For nonzero w, reflects v across the plane through the origin perpendicular to w. -/ def reflect3 (w v : Q3) : Q3 := sub3 v (scale3 (2 * dot3 w v / sq3 w) w)
/-- For a unit normal n, sends n to the positive third axis by a reflection, using the identity when n is already that axis. -/ def flatten3 (n v : Q3) : Q3 :=
  if n.z = 1 then v else reflect3 (sub3 n axis3) v
/-- Takes the first two coordinates after flattening the plane perpendicular to n. -/ def plane2 (n v : Q3) : Q2 := ⟨(flatten3 n v).x, (flatten3 n v).y⟩
/-- Divides the cross product of two side vectors by the supplied signed doubled area to construct a rational normal. -/ def rationalNormal (u v : Q3) (δ : Rat) : Q3 := scale3 (1/δ) (cross3 u v)
end ConvexUnfolding.RationalArea

namespace ConvexUnfolding.LinearFeasibility
open Lean.Grind Std
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Coefficients of the strict affine inequality a·x + c > 0 in one variable. -/ structure One (K : Type u) where
  a : K
  c : K
/-- Coefficients of the strict affine inequality a·x + b·y + c > 0 in two variables. -/ structure Two (K : Type u) where
  a : K
  b : K
  c : K
variable [DecidableLT K] [DecidableEq K]
/-- Tests constant inequalities and compares every lower bound with every upper bound to decide one-variable strict feasibility over an ordered field. -/ def check1 {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (One R)) : Bool :=
  (qs.all fun q => decide (q.a=0 → 0<q.c)) &&
  (qs.all fun p => qs.all fun n => decide (0<p.a → n.a<0 → 0<p.a*n.c-n.a*p.c))
/-- Retains the second-variable and constant coefficients of a row whose first coefficient is zero. -/ def project (q : Two K) : One K := ⟨q.b, q.c⟩
/-- Eliminates the first variable by combining a positive-coefficient row with a negative-coefficient row. -/ def combine {R : Type v} [Ring R] (p n : Two R) : One R := ⟨p.a*n.b-n.a*p.b, p.a*n.c-n.a*p.c⟩
/-- Projects zero-coefficient rows and combines rows of opposite signs to eliminate the first variable. -/ def eliminate {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R)) : List (One R) :=
  ((qs.filter fun q => decide (q.a=0)).map project) ++
  ((qs.filter fun p => decide (0<p.a)).flatMap fun p =>
    (qs.filter fun n => decide (n.a<0)).map (combine p))
/-- Tests strict feasibility over an ordered field by eliminating the first variable and checking the remaining inequalities. -/ def check2 {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R)) : Bool := check1 (eliminate qs)
end ConvexUnfolding.LinearFeasibility

namespace ConvexUnfolding.TriangleSemantics
open Lean.Grind Std
/-- A planar point represented by its two coordinates. -/ abbrev Point (K : Type u) := K × K
/-- A planar triangle specified by three ordered corners. -/ structure Triangle (K : Type u) where
  a : Point K
  b : Point K
  c : Point K
variable {K : Type u} [Field K]
/-- Gives the determinant of the vectors b−a and p−a, the signed doubled area of triangle abp. -/ def orient (a b p : Point K) : K := (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- The three ordered corners have strictly positive signed doubled area. -/ def Counterclockwise (t : Triangle K) : Prop := 0 < orient t.a t.b t.c
end ConvexUnfolding.TriangleSemantics

namespace Complexity
/-- A binary word is a finite list of bits. -/ abbrev Word := List Bool
/-- A language specifies which binary words are members. -/ abbrev Language := Word → Prop
/-- The polynomial clock with coefficient c and exponent k on size n is c times (n + 1) to the power k. -/ def powerBound (coefficient exponent inputSize : Nat) : Nat :=
  coefficient * Nat.pow (inputSize + 1) exponent
/-- Encode an ordered pair by prefixing the concatenated words with the first word’s length in unary followed by a zero bit. -/ def pairWords (x y : Word) : Word := List.replicate x.length true ++ false :: (x ++ y)
/-- A machine accepts an input if some finite run ends with decision true. -/ def Accepts (M : Machine) (input : Word) : Prop := ∃ time tape, runInput M time input = some (true, tape)
/-- One polynomial in input length bounds the time until this machine halts on every input. -/ def PolynomialTimeMachine (M : Machine) : Prop := ∃ coefficient exponent, ∀ input : Word,
    ∃ time decision tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (decision, tape)
/-- One deterministic machine outputs the specified word function and halts with decision true within a uniform polynomial time bound. -/ def PolyTime (f : Word → Word) : Prop := ∃ M : Machine, ∃ coefficient exponent, ∀ input : Word,
    ∃ time tape,
      time ≤ powerBound coefficient exponent input.length ∧
      runInput M time input = some (true, tape) ∧
      tape.output = f input
/-- A language belongs to NP if an input is a member exactly when some polynomial-length witness makes a polynomial-time verifier accept the encoded input–witness pair. -/ def InNP (L : Language) : Prop := ∃ M : Machine, ∃ coefficient exponent,
    PolynomialTimeMachine M ∧
    ∀ input, L input ↔
      ∃ witness : Word,
        witness.length ≤ powerBound coefficient exponent input.length ∧
        Accepts M (pairWords input witness)
/-- A polynomial-time many-one reduction maps each source word to a target word with the same membership truth value. -/ def PolyRed (A B : Language) : Prop := ∃ f : Word → Word, PolyTime f ∧ ∀ input, A input ↔ B (f input)
/-- A language is NP-hard when every language in NP admits a polynomial-time many-one reduction to it. -/ def NPHard (L : Language) : Prop := ∀ A : Language, InNP A → PolyRed A L
/-- A language is NP-complete when it belongs to NP and is NP-hard. -/
def NPComplete (L : Language) : Prop := InNP L ∧ NPHard L
end Complexity

namespace ConvexUnfolding.SectionI.Strong.MixedFeasibility
open Lean.Grind Std
open ConvexUnfolding.LinearFeasibility
attribute [local instance] Semiring.natCast Ring.intCast
/-- Tests positivity for a strict row and nonnegativity for a weak row. -/ def holdsB {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R]
    (st : Bool) (v : R) : Bool :=
  decide (0 ≤ v) && (!st || decide (0 < v))
/-- Checks constant rows and all pairs of opposing bounds, retaining strictness if either bound is strict. -/ def check1M {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R] [DecidableEq R]
    (qs : List (LinearFeasibility.One R × Bool)) : Bool :=
  (qs.all fun q => !decide (q.1.a=0) || holdsB q.2 q.1.c) &&
  (qs.all fun p => qs.all fun n => !decide (0<p.1.a) || !decide (n.1.a<0) ||
    holdsB (p.2 || n.2) (p.1.a*n.1.c-n.1.a*p.1.c))
/-- Eliminates the first variable from a mixed system, marking a combined row strict if either constituent row is strict. -/ def eliminateM {R : Type v} [Ring R] [LT R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R × Bool)) : List (LinearFeasibility.One R × Bool) :=
  ((qs.filter fun q => decide (q.1.a=0)).map fun q => (⟨q.1.b, q.1.c⟩, q.2)) ++
  ((qs.filter fun p => decide (0<p.1.a)).flatMap fun p =>
    (qs.filter fun n => decide (n.1.a<0)).map fun n => (combine p.1 n.1, p.2 || n.2))
/-- Tests a two-variable system of strict and weak affine inequalities over an ordered field by elimination. -/ def check2M {R : Type v} [Ring R] [LE R] [LT R] [DecidableLE R] [DecidableLT R] [DecidableEq R]
    (qs : List (Two R × Bool)) : Bool := check1M (eliminateM qs)
end ConvexUnfolding.SectionI.Strong.MixedFeasibility

namespace ConvexUnfolding.TriangleDecision
open Lean.Grind Std TriangleSemantics LinearFeasibility
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Represents the oriented half-plane to the left of the directed segment from u to v as an affine inequality. -/ def edge (u v : Point K) : Two K := ⟨u.2-v.2, v.1-u.1, (v.2-u.2)*u.1-(v.1-u.1)*u.2⟩
/-- Collects the six inward edge inequalities for two counterclockwise triangles. -/ def constraints (s t : Triangle K) : List (Two K) := [edge s.a s.b, edge s.b s.c, edge s.c s.a,
   edge t.a t.b, edge t.b t.c, edge t.c t.a]
variable [DecidableLT K] [DecidableEq K]
/-- Decides counterclockwise orientation by comparing signed doubled area with zero. -/ instance counterclockwiseDecidable (t : Triangle K) : Decidable (Counterclockwise t) :=
  inferInstanceAs (Decidable (0 < orient t.a t.b t.c))
/-- For counterclockwise triangles, tests whether the two open interiors intersect by solving their six strict edge inequalities. -/ def intersects (s t : Triangle K) : Bool := check2 (constraints s t)
/-- For counterclockwise triangles, tests whether their open interiors are disjoint. -/ def disjoint (s t : Triangle K) : Bool := !(intersects s t)
/-- Requires both triangles to be counterclockwise and tests that their open interiors are disjoint. -/ def validDisjoint (s t : Triangle K) : Bool :=
  decide (Counterclockwise s ∧ Counterclockwise t) && disjoint s t
end ConvexUnfolding.TriangleDecision

namespace ConvexUnfolding.BinaryTarget
/-- A binary string used to encode a mesh or an edge mask. -/ abbrev Word := Complexity.Word
/-- The natural number represented by one bit. -/ def bitValue (b : Bool) : Nat := if b then 1 else 0
/-- Reads bits most significant first, starting from the supplied accumulator. -/ def evalBits (a : Nat) : Word → Nat
  | [] => a
  | b :: bs => evalBits (2*a+bitValue b) bs
/-- Consumes a specified number of bits, returning the accumulated integer and the remaining input. -/ def readBits : Nat → Nat → Word → Option (Nat × Word)
  | 0, a, bs => some (a,bs)
  | _+1, _, [] => none
  | k+1, a, b::bs => readBits k (2*a+bitValue b) bs
/-- Counts leading zeroes, reads the corresponding binary suffix and subtracts one to recover the encoded natural number. -/ def scanNat (zeros : Nat) : Word → Option (Nat × Word)
  | [] => none
  | false::bs => scanNat (zeros+1) bs
  | true::bs => (readBits zeros 1 bs).map fun p => (p.1-1,p.2)
/-- Decodes one natural number from the Elias gamma code of its successor and returns the unread suffix. -/ def parseNat : Word → Option (Nat × Word) := scanNat 0
/-- A sign, numerator magnitude and denominator minus one, encoding a rational number with positive denominator. -/ structure RationalCode where
  negative : Bool
  numerator : Nat
  denominatorMinusOne : Nat
deriving DecidableEq, Repr
/-- The numerator and denominator are coprime, and zero has positive sign. -/ def RationalCode.Canonical (q : RationalCode) : Prop := Nat.gcd q.numerator (q.denominatorMinusOne+1)=1 ∧
    (q.numerator=0 → q.negative=false)
/-- Decides canonical form using the gcd and sign conditions. -/ instance (q : RationalCode) : Decidable q.Canonical := by
  unfold RationalCode.Canonical
  infer_instance
/-- The signed rational number represented by a rational code. -/ def RationalCode.value (q : RationalCode) : Rat :=
  Rat.ofInt (if q.negative then -(Int.ofNat q.numerator) else Int.ofNat q.numerator) /
    Rat.ofInt (Int.ofNat (q.denominatorMinusOne+1))
/-- Reads a sign and two natural numbers and accepts the resulting rational code only in canonical form. -/ def parseRat : Word → Option (RationalCode × Word)
  | [] => none
  | sign::bits => do
      let (n,rest) ← parseNat bits
      let (d,tail) ← parseNat rest
      let q : RationalCode := ⟨sign,n,d⟩
      if q.Canonical then some (q,tail) else none
/-- Applies a prefix parser a specified number of times, returning the records in input order and the unread suffix. -/ def readMany {α : Type} (p : Word → Option (α × Word)) : Nat → Word → Option (List α × Word)
  | 0,bits => some ([],bits)
  | n+1,bits => do
      let (a,rest) ← p bits
      let (as,tail) ← readMany p n rest
      some (a::as,tail)
/-- Three rational coordinate codes for a spatial vertex. -/ structure VertexCode where
  x : RationalCode
  y : RationalCode
  z : RationalCode
deriving DecidableEq, Repr
/-- Three vertex indices and a rational certificate for the triangle’s doubled area. -/ structure FaceCode where
  a : Nat
  b : Nat
  c : Nat
  area : RationalCode
deriving DecidableEq, Repr
/-- The ordered vertex and face records decoded from the mesh word. -/ structure Data where
  vertices : List VertexCode
  faces : List FaceCode
deriving DecidableEq, Repr
/-- Reads three canonical rational coordinates for one vertex. -/ def parseVertex (bits : Word) : Option (VertexCode × Word) := do
  let (x,s1) ← parseRat bits
  let (y,s2) ← parseRat s1
  let (z,s3) ← parseRat s2
  some (⟨x,y,z⟩,s3)
/-- Reads the three vertex indices and the rational doubled-area certificate of one face. -/ def parseFace (bits : Word) : Option (FaceCode × Word) := do
  let (a,s1) ← parseNat bits
  let (b,s2) ← parseNat s1
  let (c,s3) ← parseNat s2
  let (d,s4) ← parseRat s3
  some (⟨a,b,c,d⟩,s4)
/-- The four-byte CUN format header with version byte one. -/ def magic : Word := "01000011010101010100111000000001".toList.map (·=='1')
/-- Checks the CUN-v1 header and record counts, then reads all vertex and face records and requires exact end of input. -/ def parse (bits : Word) : Option Data := do
  if bits.take 32 = magic then do
    let (nv,s1) ← parseNat (bits.drop 32)
    if nv≤s1.length/9 then do
      let (vs,s2) ← readMany parseVertex nv s1
      let (nf,s3) ← parseNat s2
      if nf≤s3.length/6 then do
        let (fs,s4) ← readMany parseFace nf s3
        if s4=[] then some ⟨vs,fs⟩ else none
      else none
    else none
  else none
end ConvexUnfolding.BinaryTarget

namespace Complexity
/-- A binary-branching machine offers two choices of instruction at each state and scanned symbol. -/ structure NMachine where
  states : Nat
  start : Fin (states + 1)
  code : Bool → Fin (states + 1) → Symbol → Instruction (states + 1)
/-- Execute the instructions selected by successive choice bits, returning a decision and tape on halting or no result if the bits run out first. -/ def NMachine.run (M : NMachine) :
    List Bool → Fin (M.states + 1) → Tape → Option (Bool × Tape)
  | [], _, _ => none
  | c :: choices, q, t =>
    match M.code c q t.read with
    | .halt b => some (b, t)
    | .step a d q' => M.run choices q' ((t.write a).move d)
end Complexity

namespace ConvexUnfolding.CountingBridge
open Complexity
/-- Sum a natural-valued function over all binary words of the specified length. -/ def sumWords : Nat → (Word → Nat) → Nat
  | 0, f => f []
  | n + 1, f =>
      sumWords n (fun w => f (false :: w)) +
      sumWords n (fun w => f (true :: w))
/-- Count the binary words of the specified length on which the Boolean test returns true. -/ def countWords (n : Nat) (check : Word → Bool) : Nat := sumWords n (fun w => if check w then 1 else 0)
end ConvexUnfolding.CountingBridge

namespace ConvexUnfolding.SATEncoding
open Complexity.SAT
/-- The variable list covers a formula if it contains the index of every literal occurring in every clause. -/ def Covers (variables : List Nat) (f : CNF) : Prop := ∀ c ∈ f, ∀ l ∈ c, l.var ∈ variables
end ConvexUnfolding.SATEncoding

namespace ConvexUnfolding.RationalTriangleTransfer
open Lean.Grind Std TriangleSemantics LinearFeasibility TriangleDecision
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Embeds a rational coordinate into the ordered field used for planar geometry. -/ abbrev embed (q : Rat) : K := Field.NormNum.ofRat q
end ConvexUnfolding.RationalTriangleTransfer

namespace ConvexUnfolding.CountingBridge
open Complexity
/-- An accepting halt contributes one, a rejecting halt contributes zero, and a step contributes the continuation count at the next state and tape. -/ def instructionCount {states : Nat} (next : Fin states → Tape → Nat) (t : Tape) :
    Instruction states → Nat
  | .halt b => if b then 1 else 0
  | .step a d q => next q ((t.write a).move d)
/-- Count accepting instruction paths within the step budget, counting identical alternative instructions at a configuration only once. -/ def pathCount (M : NMachine) : Nat → Fin (M.states + 1) → Tape → Nat
  | 0, _, _ => 0
  | fuel + 1, q, t =>
      instructionCount (pathCount M fuel) t (M.code false q t.read) +
        if M.code true q t.read = M.code false q t.read then 0
        else instructionCount (pathCount M fuel) t (M.code true q t.read)
end ConvexUnfolding.CountingBridge

namespace ConvexUnfolding.PlaneRigidity
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K]
/-- The origin of the coordinate plane. -/ def zero : Point K := (0,0)
/-- Adds two planar vectors coordinate by coordinate. -/ def add (u v : Point K) : Point K := (u.1+v.1, u.2+v.2)
/-- Subtracts the second planar vector from the first coordinate by coordinate. -/ def sub (u v : Point K) : Point K := (u.1-v.1, u.2-v.2)
/-- Takes the ordinary dot product of two planar vectors. -/ def dot (u v : Point K) : K := u.1*v.1+u.2*v.2
/-- Gives the squared Euclidean length of a planar vector. -/ def sq (u : Point K) : K := dot u u
/-- Forms a times u plus b times the vector obtained by turning u counterclockwise through a right angle. -/ def hinge (u : Point K) (a b : K) : Point K := (a*u.1-b*u.2, a*u.2+b*u.1)
end ConvexUnfolding.PlaneRigidity

namespace ConvexUnfolding.SupportingFaces
open Lean.Grind Std
/-- A spatial point with three coordinates in the chosen scalar type. -/ structure Point3 (K : Type u) where
  x : K
  y : K
  z : K
deriving DecidableEq
variable {K : Type u} [Field K]
/-- Takes the ordinary three-coordinate dot product. -/ def dot (p q : Point3 K) : K := p.x*q.x+p.y*q.y+p.z*q.z
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- States that p is one of the three specified spatial points. -/ def Corners (a b c : Point3 K) (p : Point3 K) : Prop := p=a ∨ p=b ∨ p=c
/-- Uses coordinate equality to decide whether a point is one of the three corners. -/ instance [DecidableEq K] (a b c p : Point3 K) : Decidable (Corners a b c p) :=
  inferInstanceAs (Decidable (p=a ∨ p=b ∨ p=c))
/-- Checks that the three listed corners lie on the supporting plane n·p = d and every other listed point lies strictly below it. -/ def checkRationalSupport (vs : List (Point3 Rat)) (a b c n : Point3 Rat)
    (d : Rat) : Bool :=
  decide (a∈vs) && decide (b∈vs) && decide (c∈vs) &&
  decide (dot n a=d) && decide (dot n b=d) && decide (dot n c=d) &&
  vs.all (fun p => decide (Corners a b c p ∨ dot n p<d))
end ConvexUnfolding.SupportingFaces

namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic
open Complexity
/-- Interpret false as zero and true as one. -/ def bit (b : Bool) : Nat := if b then 1 else 0
/-- Interpret the word as a little-endian binary natural number, with the empty word representing zero. -/ def value : Word → Nat
  | [] => 0
  | b::bs => bit b+2*value bs
end ConvexUnfolding.TargetRuntime.BinaryArithmetic

namespace ConvexUnfolding.RationalTreeDevelopment
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity
attribute [local instance] Semiring.natCast Ring.intCast
/-- Stores two squared side lengths, their dot product, and a rational doubled-area parameter. -/ structure MetricData where
  s : Rat
  p : Rat
  t : Rat
  delta : Rat
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Reads the first, second, or third corner of a planar triangle by its index. -/ def corner (q : Triangle K) (i : Fin 3) : Point K :=
  if i.val=0 then q.a else if i.val=1 then q.b else q.c
end ConvexUnfolding.RationalTreeDevelopment

namespace ConvexUnfolding.RationalDevelopmentCertificate
open Lean.Grind Std TriangleSemantics TriangleDecision RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- A planar triangle has nonzero signed doubled area. -/ def Nondegenerate (q : Triangle K) : Prop := orient q.a q.b q.c≠0
/-- Exchanges the second and third corners while keeping the first fixed. -/ def swap (q : Triangle K) : Triangle K := ⟨q.a,q.c,q.b⟩
variable [DecidableLT K] [DecidableEq K]
/-- Reverses the last two corners when needed to give a nondegenerate triangle counterclockwise orientation. -/ def positiveOrder (q : Triangle K) : Triangle K :=
  if 0<orient q.a q.b q.c then q else swap q
/-- Orders both triangles counterclockwise and checks nondegeneracy and disjoint interiors. -/ def checkPair (s t : Triangle K) : Bool := validDisjoint (positiveOrder s) (positiveOrder t)
/-- Decides nondegeneracy by testing the orientation determinant against zero. -/ instance nondegenerateDecidable (q : Triangle K) : Decidable (Nondegenerate q) :=
  inferInstanceAs (Decidable (orient q.a q.b q.c≠0))
/-- Checks that each of the first F planar triangles is nondegenerate and that each distinct pair has disjoint interiors. -/ def checkLayout (F : Nat) (q : Nat → Triangle K) : Bool :=
  (List.range F).all fun i => decide (Nondegenerate (q i)) &&
    (List.range F).all fun j => decide (i=j) || checkPair (q i) (q j)
end ConvexUnfolding.RationalDevelopmentCertificate

namespace ConvexUnfolding.TargetRuntime.BinaryArithmetic
open Complexity
/-- A canonical little-endian numeral is empty for zero and ends in a one bit for every positive value. -/ def Canonical (w : Word) : Prop := w=[] ∨ ∃bs, w=bs++[true]
end ConvexUnfolding.TargetRuntime.BinaryArithmetic

namespace ConvexUnfolding.CanonicalTreeUnfolding
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- For a valid hinge and metric data, places the third corner of the child on the opposite side of the hinge from the parent’s third corner. -/ def oppositeTip [DecidableLT K] (a b p : Point K) (g δ : K) : Point K :=
  add a (hinge (sub b a) (g/sq (sub b a))
    ((if 0<orient a b p then -δ else δ)/sq (sub b a)))
/-- For two distinct corner indices, returns the third index. -/ def remaining (i j : Fin 3) : Fin 3 :=
  if i≠0 ∧ j≠0 then 0 else if i≠1 ∧ j≠1 then 1 else 2
/-- Returns the absolute value of the rational doubled-area parameter. -/ def positiveDelta (δ : Rat) : Rat := if 0<δ then δ else -δ
/-- Keeps the two designated parent corners as the hinge and uses the child metric data to place its third corner. -/ def placeChild (parent : Triangle Rat) (left right : Fin 3) (data : MetricData) :
    Triangle Rat :=
  let a := corner parent left
  let b := corner parent right
  let p := corner parent (remaining left right)
  ⟨a,b,oppositeTip a b p data.p (positiveDelta data.delta)⟩
/-- Builds the layout in parent-before-child order, extending the previous layout by one face at each step. -/ def canonicalPrefix (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) : Nat → Nat → Triangle Rat
  | 0 => fun _ => root
  | n+1 =>
      let old := canonicalPrefix root parent left right data n
      fun i => if i=n+1 then placeChild (old (parent i)) (left i) (right i) (data i)
        else old i
/-- Computes the planar layout for F ordered faces from the root triangle and the prescribed hinges and metrics. -/ def canonicalLayout (F : Nat) (root : Triangle Rat) (parent : Nat → Nat)
    (left right : Nat → Fin 3) (data : Nat → MetricData) : Nat → Triangle Rat :=
  canonicalPrefix root parent left right data (F-1)
end ConvexUnfolding.CanonicalTreeUnfolding

namespace ConvexUnfolding.SpatialDevelopmentCertificate
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate
attribute [local instance] Semiring.natCast Ring.intCast
/-- A triangle described by three rational spatial vertices. -/ structure SpatialTriangle where
  a : RationalArea.Q3
  b : RationalArea.Q3
  c : RationalArea.Q3
/-- The spatial side vector from the first vertex to the second. -/ def sideU (q : SpatialTriangle) : RationalArea.Q3 := RationalArea.sub3 q.b q.a
/-- The spatial side vector from the first vertex to the third. -/ def sideV (q : SpatialTriangle) : RationalArea.Q3 := RationalArea.sub3 q.c q.a
/-- Computes the Gram data of the two sides at the first vertex and records the supplied doubled-area parameter. -/ def spatialData (q : SpatialTriangle) (delta : Rat) : MetricData :=
  ⟨RationalArea.sq3 (sideU q), RationalArea.dot3 (sideU q) (sideV q),
    RationalArea.sq3 (sideV q), delta⟩
/-- Converts a rational coordinate record into an ordered pair of planar coordinates. -/ def pointOfQ2 (p : RationalArea.Q2) : Point Rat := (p.x,p.y)
/-- Places the first corner at the origin and flattens the two incident spatial sides using the supplied doubled-area certificate. -/ def spatialRoot (q : SpatialTriangle) (delta : Rat) : Triangle Rat :=
  let n := RationalArea.rationalNormal (sideU q) (sideV q) delta
  ⟨zero, pointOfQ2 (RationalArea.plane2 n (sideU q)),
    pointOfQ2 (RationalArea.plane2 n (sideV q))⟩
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- The planar and spatial triangles have the same three squared side lengths in corresponding corner order. -/ def Develops (q : Triangle K) (s : SpatialTriangle) : Prop :=
  sq (sub q.b q.a)=embed (RationalArea.sq3 (sideU s)) ∧
  sq (sub q.c q.a)=embed (RationalArea.sq3 (sideV s)) ∧
  sq (sub q.b q.c)=embed (RationalArea.sq3 (RationalArea.sub3 (sideU s) (sideV s)))
end ConvexUnfolding.SpatialDevelopmentCertificate

namespace ConvexUnfolding.SectionI.Strong.ClosedContact
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.LinearFeasibility
open ConvexUnfolding.TriangleDecision ConvexUnfolding.RationalTriangleTransfer
open ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.MixedFeasibility
attribute [local instance] Semiring.natCast Ring.intCast
variable {K : Type u} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
/-- Gives both counterclockwise triangles’ closed edge inequalities with the edge opposite corner k of the first triangle made strict. -/ def sysFor (s t : Triangle K) (k : Fin 3) : List (Two K × Bool) :=
  [(edge s.a s.b, decide (k.val=2)), (edge s.b s.c, decide (k.val=0)),
   (edge s.c s.a, decide (k.val=1)),
   (edge t.a t.b, false), (edge t.b t.c, false), (edge t.c t.a, false)]
variable [DecidableLT K] [DecidableEq K] [DecidableLE K]
/-- Supplies the nonzero modulus needed to use 0, 1 and 2 as indices of the three triangle corners. -/ theorem ccwContact._proof_1 : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
attribute [local instance high] ccwContact._proof_1
/-- For counterclockwise triangles, checks that their closed intersection lies in the convex hull of the marked corners of the first triangle. -/ def ccwContact (s t : Triangle K) (g : Fin 3 → Bool) : Bool :=
  (g 0 || !check2M (sysFor s t 0)) && (g 1 || !check2M (sysFor s t 1)) &&
    (g 2 || !check2M (sysFor s t 2))
/-- Exchanges the second and third corner indices and fixes the first. -/ def swapIdx (k : Fin 3) : Fin 3 := if k.val=1 then 2 else if k.val=2 then 1 else 0
/-- Reorders the marked corners to follow the orientation convention used for the first triangle. -/ def orderMask (s : Triangle K) (g : Fin 3 → Bool) : Fin 3 → Bool :=
  if 0<orient s.a s.b s.c then g else fun k => g (swapIdx k)
/-- Checks nondegeneracy and that the triangles’ closed intersection lies in the convex hull of the marked corners of the first triangle. -/ def strongPair (s t : Triangle K) (g : Fin 3 → Bool) : Bool :=
  decide (Counterclockwise (positiveOrder s) ∧ Counterclockwise (positiveOrder t)) &&
    ccwContact (positiveOrder s) (positiveOrder t) (orderMask s g)
end ConvexUnfolding.SectionI.Strong.ClosedContact

namespace ConvexUnfolding.ConnectedDevelopment
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate
attribute [local instance] Semiring.natCast Ring.intCast
/-- Reads one of the three rational spatial vertices by corner index. -/ def spatialCorner (q : SpatialTriangle) (i : Fin 3) : RationalArea.Q3 :=
  if i.val=0 then q.a else if i.val=1 then q.b else q.c
end ConvexUnfolding.ConnectedDevelopment

namespace ConvexUnfolding.BinarySource
open Complexity.SAT ConvexUnfolding.BinaryTarget
open ConvexUnfolding.SATEncoding
/-- A binary string used for the CNF source encoding. -/ abbrev Word := Complexity.Word
/-- A CNF formula together with its declared number of variables. -/ structure Source where
  variables : Nat
  clauses : CNF
deriving DecidableEq, Repr
/-- The four-byte CNS format header with version byte one. -/ def magic : Word := "01000011010011100101001100000001".toList.map (·=='1')
end ConvexUnfolding.BinarySource

namespace ConvexUnfolding.BoundedDevelopmentCertificate
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate ConnectedDevelopment RationalArea
/-- Checks that the rational doubled-area certificate is nonzero and that its square equals the squared norm of the spatial cross product. -/ def checkArea (s : SpatialTriangle) (delta : Rat) : Bool :=
  decide (delta≠0) && decide (delta*delta=sq3 (cross3 (sideU s) (sideV s)))
/-- Checks equality of the three corresponding squared side lengths of a rational planar triangle and a spatial triangle. -/ def checkMetrics (q : Triangle Rat) (s : SpatialTriangle) : Bool := by
  letI : Decidable (Develops q s) := by unfold Develops; infer_instance
  exact decide (Develops q s)
end ConvexUnfolding.BoundedDevelopmentCertificate

namespace ConvexUnfolding.DeterministicTreeChecker
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate ConnectedDevelopment BoundedDevelopmentCertificate CanonicalTreeUnfolding
/-- Stores a spatial triangle, its doubled-area certificate, and the parent face and two parent corners of its incoming hinge. -/ structure FaceRecord where
  triangle : SpatialTriangle
  area : Rat
  parent : Nat
  left : Fin 3
  right : Fin 3
/-- Supplies the nonzero size of the three-corner index type used in the default face record. -/ theorem defaultRecord._proof_1 : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
attribute [local instance high] defaultRecord._proof_1
/-- Supplies a degenerate triangle and zero area for a record lookup outside the list. -/ def defaultRecord : FaceRecord := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,0,0,0,1⟩
/-- A tree-checker input is a list of face records in parent-before-child order. -/ abbrev Input := List FaceRecord
/-- Reads face record i, returning the default record past the end of the list. -/ def record (input : Input) (i : Nat) : FaceRecord := input.getD i defaultRecord
/-- Returns the spatial triangle in face record i. -/ def face (input : Input) (i : Nat) : SpatialTriangle := (record input i).triangle
/-- Returns the rational doubled-area certificate in face record i. -/ def area (input : Input) (i : Nat) : Rat := (record input i).area
/-- Returns the parent index recorded for face i. -/ def parent (input : Input) (i : Nat) : Nat := (record input i).parent
/-- Returns the parent corner identified with the first vertex of child face i. -/ def left (input : Input) (i : Nat) : Fin 3 := (record input i).left
/-- Returns the parent corner identified with the second vertex of child face i. -/ def right (input : Input) (i : Nat) : Fin 3 := (record input i).right
/-- Requires an earlier parent and matches the first two child vertices to distinct specified spatial corners of that parent. -/ def LinkValid (input : Input) (i : Nat) : Prop := parent input i < i ∧ left input i ≠ right input i ∧
  (face input i).a = spatialCorner (face input (parent input i)) (left input i) ∧
  (face input i).b = spatialCorner (face input (parent input i)) (right input i)
/-- Decides a parent link by comparing record indices, corner indices and rational spatial coordinates. -/ instance (input : Input) (i : Nat) : Decidable (LinkValid input i) := by
  unfold LinkValid
  infer_instance
/-- Checks that the list is nonempty, that every doubled-area certificate is positive and correct, and that every nonroot parent link is valid. -/ def checkInput (input : Input) : Bool := decide (0 < input.length) &&
  (List.range input.length).all (fun i =>
    decide (0 < area input i) && checkArea (face input i) (area input i)) &&
  (List.range input.length).all (fun i => decide (i = 0) || decide (LinkValid input i))
/-- Constructs the canonical rational planar development by placing the root triangle and attaching children along their recorded parent edges. -/ def candidate (input : Input) : Nat → Triangle Rat :=
  canonicalLayout input.length (spatialRoot (face input 0) (area input 0))
    (parent input) (left input) (right input)
    (fun i => spatialData (face input i) (area input i))
/-- Tests whether each nonroot planar triangle attaches by its first two vertices to the designated corners of an earlier parent. -/ def checkTree (input : Input) (q : Nat → Triangle Rat) : Bool :=
  (List.range input.length).all fun i => decide (i=0) ||
    (decide (parent input i<i) &&
      decide ((q i).a=corner (q (parent input i)) (left input i)) &&
      decide ((q i).b=corner (q (parent input i)) (right input i)))
/-- Checks the input and canonical layout for valid hinges, preservation of triangle metrics, and pairwise disjoint face interiors. -/ def check (input : Input) : Bool :=
  let q := candidate input
  checkInput input && checkTree input q &&
    (List.range input.length).all (fun i => checkMetrics (q i) (face input i)) &&
    checkLayout input.length q
end ConvexUnfolding.DeterministicTreeChecker
namespace ConvexUnfolding.MaskPermutation
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding
/-- The six possible orderings of the three corners of a triangle. -/ inductive Order where
  | abc | acb | bac | bca | cab | cba
  deriving DecidableEq, Repr
/-- Reverses a corner permutation so that reordered positions can be recovered from original indices. -/ def Order.inverse : Order → Order
  | .abc => .abc | .acb => .acb | .bac => .bac
  | .bca => .cab | .cab => .bca | .cba => .cba
/-- Supplies the nonzero size of the three-corner index type used in the permutation tables. -/ theorem Order.first._proof_1 : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
attribute [local instance high] Order.first._proof_1
/-- Returns the original corner index placed first by this permutation. -/ def Order.first : Order → Fin 3
  | .abc | .acb => 0 | .bac | .bca => 1 | .cab | .cba => 2
/-- Returns the original corner index placed second by this permutation. -/ def Order.second : Order → Fin 3
  | .abc | .cba => 1 | .acb | .bca => 2 | .bac | .cab => 0
/-- Returns the original corner index placed third by this permutation. -/ def Order.third : Order → Fin 3
  | .abc | .bac => 2 | .acb | .cab => 1 | .bca | .cba => 0
/-- Maps a position in the reordered triangle to the corresponding original corner index. -/ def Order.index (p : Order) (i : Fin 3) : Fin 3 :=
  if i.val=0 then p.first else if i.val=1 then p.second else p.third
/-- For distinct corner indices, chooses the unique triangle ordering that puts them first and second. -/ def fromPair (a b : Fin 3) : Order :=
  if a=0 then (if b=1 then .abc else .acb)
  else if a=1 then (if b=0 then .bac else .bca)
  else (if b=0 then .cab else .cba)
/-- Reorders the three vertices of a spatial triangle according to a corner permutation. -/ def spatial (p : Order) (q : SpatialTriangle) : SpatialTriangle :=
  ⟨spatialCorner q p.first, spatialCorner q p.second, spatialCorner q p.third⟩
end ConvexUnfolding.MaskPermutation
namespace ConvexUnfolding.SectionI.Strong.StrongTreeChecker
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTriangleTransfer
open ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.RationalDevelopmentCertificate
open ConvexUnfolding.SpatialDevelopmentCertificate ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.DeterministicTreeChecker
open ConvexUnfolding.SectionI.Strong.ClosedContact
/-- Follows a glued first or second child corner to its corresponding parent corner, stopping at the root or a third corner. -/ def climbStep (input : Input) (s : Nat × Nat) : Nat × Nat :=
  if s.1=0 ∨ s.2=2 then s
  else (parent input s.1, if s.2=0 then (left input s.1).val else (right input s.1).val)
/-- Iterates parent-corner identification for the given number of steps. -/ def climb (input : Input) : Nat → Nat × Nat → Nat × Nat
  | 0, s => s
  | n+1, s => climb input n (climbStep input s)
/-- Follows a face corner up the tree for as many steps as there are faces to find its representative. -/ def top (input : Input) (i k : Nat) : Nat × Nat := climb input input.length (i, k)
/-- Marks a corner of face i when its representative agrees with that of some corner of face j. -/ def glueMask (input : Input) (i j : Nat) (k : Fin 3) : Bool :=
  decide (top input i k.val=top input j 0) || decide (top input i k.val=top input j 1) ||
    decide (top input i k.val=top input j 2)
/-- Checks each ordered pair of distinct developed faces for precisely the closed contacts prescribed by their corner identifications. -/ def checkStrong (input : Input) (q : Nat → Triangle Rat) : Bool :=
  (List.range input.length).all fun i => (List.range input.length).all fun j =>
    decide (i=j) || strongPair (q i) (q j) (glueMask input i j)
/-- Adds the prescribed closed-contact test to the weak check of the canonical tree development. -/ def check (input : Input) : Bool :=
  DeterministicTreeChecker.check input && checkStrong input (candidate input)
end ConvexUnfolding.SectionI.Strong.StrongTreeChecker
namespace ConvexUnfolding.MaskAdapter
open Lean.Grind Std TriangleSemantics RationalTriangleTransfer PlaneRigidity RationalTreeDevelopment RationalDevelopmentCertificate SpatialDevelopmentCertificate ConnectedDevelopment CanonicalTreeUnfolding MaskPermutation
/-- Stores a spatial triangle and its rational doubled-area certificate. -/ structure Face where
  triangle : SpatialTriangle
  area : Rat
/-- Names an edge by its two incident faces and the ordered local corner indices of its endpoints in each face. -/ structure Edge where
  face0 : Nat
  face1 : Nat
  left0 : Fin 3
  right0 : Fin 3
  left1 : Fin 3
  right1 : Fin 3
  deriving DecidableEq, Repr
/-- Stores the list of spatial faces and the list of incident edges indexed by the mask. -/
structure Mesh where
  faces : List Face
  edges : List Edge
/-- Supplies a degenerate spatial triangle with zero area for an out-of-range face lookup. -/ def defaultFace : Face := ⟨DeterministicTreeChecker.defaultRecord.triangle,0⟩
/-- Supplies the nonzero size of the three-corner index type used in the default edge. -/ theorem defaultEdge._proof_1 : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
attribute [local instance high] defaultEdge._proof_1
/-- Supplies an edge record referring to face zero and its first two corners for an out-of-range lookup. -/ def defaultEdge : Edge := ⟨0,0,0,1,0,1⟩
/-- Reads face i from the mesh, returning the default face if i is out of range. -/ def faceAt (m : Mesh) (i : Nat) : Face := m.faces.getD i defaultFace
/-- Reads edge e from the mesh, returning the default edge if e is out of range. -/ def edgeAt (m : Mesh) (e : Nat) : Edge := m.edges.getD e defaultEdge
/-- Requires two distinct incident faces and matches their two designated spatial endpoints in the stated order. -/ def EdgeValid (m : Mesh) (e : Edge) : Prop :=
  e.face0<m.faces.length ∧ e.face1<m.faces.length ∧ e.face0≠e.face1 ∧
  e.left0≠e.right0 ∧ e.left1≠e.right1 ∧
  spatialCorner (faceAt m e.face0).triangle e.left0 =
    spatialCorner (faceAt m e.face1).triangle e.left1 ∧
  spatialCorner (faceAt m e.face0).triangle e.right0 =
    spatialCorner (faceAt m e.face1).triangle e.right1
/-- Decides edge validity by finite index and rational coordinate comparisons. -/ instance (m : Mesh) (e : Edge) : Decidable (EdgeValid m e) := by
  unfold EdgeValid; infer_instance
/-- Checks that the mesh has faces, that each face has a positive valid doubled-area certificate, and that each edge has valid incidence data. -/ def checkMesh (m : Mesh) : Bool := decide (0<m.faces.length) &&
  (List.range m.faces.length).all (fun i =>
    decide (0<(faceAt m i).area) && BoundedDevelopmentCertificate.checkArea (faceAt m i).triangle (faceAt m i).area) &&
  (List.range m.edges.length).all (fun e => decide (EdgeValid m (edgeAt m e)))
/-- Records a visited source face, its corner permutation, and the parent position, parent corners and edge used to reach it. -/ structure Visit where
  source : Nat
  order : Order
  parent : Nat
  left : Fin 3
  right : Fin 3
  edge : Nat
  deriving DecidableEq, Repr
/-- Starts the traversal at face zero in its original corner order. -/ def rootVisit : Visit := ⟨0,.abc,0,0,1,0⟩
/-- Reads a visit by its traversal position, using the root visit as the default. -/ def visitAt (r : List Visit) (i : Nat) : Visit := r.getD i rootVisit
/-- Finds the first traversal position for a given source face and returns the list length if the face is absent. -/ def sourceToOrder (r : List Visit) (f : Nat) : Nat := r.findIdx (fun v => v.source==f)
/-- Converts a visit into a tree-checker record by permuting the face vertices and copying its area and parent hinge data. -/ def orderedRecord (m : Mesh) (v : Visit) : DeterministicTreeChecker.FaceRecord :=
  ⟨spatial v.order (faceAt m v.source).triangle, (faceAt m v.source).area,
    v.parent,v.left,v.right⟩
/-- Converts the whole visit list into the ordered face records used for planar development. -/ def records (m : Mesh) (r : List Visit) : DeterministicTreeChecker.Input := r.map (orderedRecord m)
/-- At a specified parent visit, appends a previously unseen neighboring face when the scanned edge is retained. -/ def scanEdge (m : Mesh) (mask : List Bool) (parent : Nat)
    (r : List Visit) (ei : Nat) : List Visit :=
  if !(mask.getD ei false) then r else
  let p := visitAt r parent
  let e := edgeAt m ei
  let next : Option (Nat × Fin 3 × Fin 3 × Fin 3 × Fin 3) :=
    if e.face0=p.source then some (e.face1,e.left0,e.right0,e.left1,e.right1)
    else if e.face1=p.source then some (e.face0,e.left1,e.right1,e.left0,e.right0)
    else none
  match next with
  | none => r
  | some (f,pa,pb,ca,cb) =>
    if r.any (fun v => v.source==f) then r
    else r ++ [⟨f,fromPair ca cb,parent,p.order.inverse.index pa,
      p.order.inverse.index pb,ei⟩]
/-- Scans the edges in index order for new faces reachable from a given parent visit. -/ def scanParent (m : Mesh) (mask : List Bool) (i : Nat) (r : List Visit) : List Visit :=
  if i<r.length then
    (List.range m.edges.length).foldl (fun s e => scanEdge m mask i s e) r
  else r
/-- Processes successive visits in breadth-first order for at most the supplied number of parent scans. -/ def bfsSteps (m : Mesh) (mask : List Bool) : Nat → Nat → List Visit → List Visit
  | 0, _, r => r
  | fuel+1, i, r => bfsSteps m mask fuel (i+1) (scanParent m mask i r)
/-- Starting at face zero of a nonempty mesh, explores the retained edges with one parent scan per face. -/ def traversal (m : Mesh) (mask : List Bool) : List Visit :=
  if m.faces.isEmpty then [] else bfsSteps m mask m.faces.length 0 [rootVisit]
/-- Matches the parent and child visit orderings against the two face incidences of an edge in either direction. -/ def Corresponds (e : Edge) (p v : Visit) : Prop := (e.face0=p.source ∧ e.face1=v.source ∧
    p.order.index v.left=e.left0 ∧ p.order.index v.right=e.right0 ∧
    v.order.first=e.left1 ∧ v.order.second=e.right1) ∨
  (e.face1=p.source ∧ e.face0=v.source ∧
    p.order.index v.left=e.left1 ∧ p.order.index v.right=e.right1 ∧
    v.order.first=e.left0 ∧ v.order.second=e.right0)
/-- Decides the correspondence by comparing the incident face and corner indices in both directions. -/ instance (e : Edge) (p v : Visit) : Decidable (Corresponds e p v) := by
  unfold Corresponds; infer_instance
/-- Requires that the child visit refers to an earlier parent and to a retained edge whose incidence agrees with their corner orderings. -/ def LinkMatches (m : Mesh) (mask : List Bool) (r : List Visit) (i : Nat) : Prop :=
  let v := visitAt r i
  v.parent<i ∧ v.edge<m.edges.length ∧ mask.getD v.edge false=true ∧
  Corresponds (edgeAt m v.edge) (visitAt r v.parent) v
/-- Decides whether a visit identifies a retained and correctly matched incoming parent edge. -/ instance (m : Mesh) (mask : List Bool) (r : List Visit) (i : Nat) :
    Decidable (LinkMatches m mask r i) := by
  unfold LinkMatches; infer_instance
/-- Checks mask length, the rooted traversal of every face exactly once, and the use of every retained edge as a parent hinge. -/ def checkRoute (m : Mesh) (mask : List Bool) (r : List Visit) : Bool :=
  decide (mask.length=m.edges.length) &&
  decide (r.length=m.faces.length) && decide (0<r.length) &&
  decide ((visitAt r 0).source=0) && decide ((visitAt r 0).order=.abc) &&
  decide (mask.count true+1=m.faces.length) &&
  (List.range r.length).all (fun i =>
    decide ((visitAt r i).source<m.faces.length ∧
      sourceToOrder r (visitAt r i).source=i)) &&
  (List.range m.faces.length).all (fun f =>
    decide (sourceToOrder r f<r.length ∧
      (visitAt r (sourceToOrder r f)).source=f)) &&
  (List.range r.length).all (fun i => decide (i=0) || decide (LinkMatches m mask r i)) &&
  (List.range m.edges.length).all (fun e => !(mask.getD e false) ||
    (List.range r.length).any (fun i => decide (0<i ∧ (visitAt r i).edge=e)))
/-- Checks the mesh, the spanning-tree route selected by the mask, and the weak planar development of its ordered faces. -/
def check (m : Mesh) (mask : List Bool) : Bool :=
  let r := traversal m mask
  checkMesh m && checkRoute m mask r && DeterministicTreeChecker.check (records m r)
end ConvexUnfolding.MaskAdapter
namespace ConvexUnfolding.BinarySource
open Complexity.SAT ConvexUnfolding.BinaryTarget ConvexUnfolding.SATEncoding
/-- The binary digits following the leading one of a positive integer, in most-significant-first order, with empty output for zero. -/ def binaryTail (n : Nat) : Word :=
  if n≤1 then [] else binaryTail (n/2) ++ [decide (n%2=1)]
termination_by n
/-- Encodes a natural number by applying Elias gamma coding to its successor. -/ def encodeNat (n : Nat) : Word :=
  let payload := binaryTail (n+1)
  List.replicate payload.length false ++ true::payload
/-- Encodes a literal as a sign bit, set for negation, followed by its variable index. -/ def encodeLiteral (l : Literal) : Word := (!l.positive)::encodeNat l.var
/-- Encodes the number of literals followed by their encodings in clause order. -/ def encodeClause (c : Clause) : Word := encodeNat c.length ++ c.flatMap encodeLiteral
/-- Writes the CNS-v1 header, the unary variable count with zero terminator, the clause count and the encoded clauses. -/ def encode (s : Source) : Word := magic ++ List.replicate s.variables true ++
  false::(encodeNat s.clauses.length ++ s.clauses.flatMap encodeClause)
end ConvexUnfolding.BinarySource
namespace ConvexUnfolding.BinaryTarget
open RationalArea SpatialDevelopmentCertificate
/-- Three vertex indices identifying a candidate triangular facet. -/ structure FacetLabel where
  a : Nat
  b : Nat
  c : Nat
deriving DecidableEq, Repr
/-- The pair of vertex indices identifying an edge. -/ abbrev EdgeLabel := Nat × Nat
/-- The ordered triple of vertex indices stored in a face record. -/ def FaceCode.label (f : FaceCode) : FacetLabel := ⟨f.a,f.b,f.c⟩
/-- The rational spatial point represented by the three vertex coordinates. -/ def VertexCode.point (v : VertexCode) : Q3 := ⟨v.x.value,v.y.value,v.z.value⟩
/-- The spatial points represented by the vertex records, in input order. -/ def points (d : Data) : List Q3 := d.vertices.map VertexCode.point
/-- Looks up a spatial point by index, with the origin as the out-of-range default. -/ def pointAt (vs : List Q3) (i : Nat) : Q3 := vs.getD i ⟨0,0,0⟩
/-- The list of vertex-index triples in the order of the face records. -/ def faceLabels (d : Data) : List FacetLabel := d.faces.map FaceCode.label
/-- All strictly increasing triples of distinct vertex indices below the given bound. -/ def candidates (n : Nat) : List FacetLabel := (List.range n).flatMap fun a =>
    (List.range n).flatMap fun b =>
      ((List.range n).filter fun c => decide (a<b ∧ b<c)).map (fun c => ⟨a,b,c⟩)
/-- The cross product of two directed sides of the indexed triangle. -/ def normal (vs : List Q3) (f : FacetLabel) : Q3 := cross3 (sub3 (pointAt vs f.b) (pointAt vs f.a))
    (sub3 (pointAt vs f.c) (pointAt vs f.a))
/-- The signed normal dot products of all vertices relative to the plane of the indexed triangle. -/ def signs (vs : List Q3) (f : FacetLabel) : List Rat :=
  vs.map fun p => dot3 (normal vs f) (sub3 p (pointAt vs f.a))
/-- Checks that the triangle has a nonzero normal and that all vertices lie in one closed half-space of its plane. -/ def supporting (vs : List Q3) (f : FacetLabel) : Bool := decide (sq3 (normal vs f)≠0) &&
    ((signs vs f).all (fun s => decide (0≤s)) ||
     (signs vs f).all (fun s => decide (s≤0)))
/-- Checks that exactly three input vertices lie in the triangle’s plane. -/ def exactlyThreeZeros (vs : List Q3) (f : FacetLabel) : Bool :=
  decide (((signs vs f).filter (fun s => decide (s=0))).length=3)
/-- Checks that the first two points extend to four affinely independent input points. -/ def fullDimension (vs : List Q3) : Bool :=
  let origin := pointAt vs 0
  let u := sub3 (pointAt vs 1) origin
  match (vs.drop 2).find? (fun p => decide (sq3 (cross3 u (sub3 p origin))≠0)) with
  | none => false
  | some v => vs.any fun p => decide (dot3 (cross3 u (sub3 v origin)) (sub3 p origin)≠0)
/-- Tests whether a given vertex index occurs in the facet triple. -/ def containsVertex (f : FacetLabel) (i : Nat) : Bool := decide (i=f.a ∨ i=f.b ∨ i=f.c)
/-- Computes the triangular supporting facets of a full-dimensional hull, requiring distinct vertices, three vertices per supporting plane and coverage of every input vertex. -/ def hullFacets (vs : List Q3) : Option (List FacetLabel) :=
  if decide (4≤vs.length ∧ vs.Nodup) && fullDimension vs then
    let fs := (candidates vs.length).filter (supporting vs)
    if fs.all (exactlyThreeZeros vs) &&
       (List.range vs.length).all (fun i => fs.any (fun f => containsVertex f i))
    then some fs else none
  else none
/-- Expresses a rational spatial point in the coordinate type used by the supporting-plane checker. -/ def supportPoint (p : Q3) : SupportingFaces.Point3 Rat := ⟨p.x,p.y,p.z⟩
/-- Converts the list of spatial vertices to the supporting-plane checker’s coordinate type. -/ def supportVertices (vs : List Q3) : List (SupportingFaces.Point3 Rat) := vs.map supportPoint
/-- Tests both normal orientations for a certificate that the plane supports exactly the three vertices of the facet. -/ def strictSupport (vs : List Q3) (f : FacetLabel) : Bool :=
  let a := supportPoint (pointAt vs f.a)
  let b := supportPoint (pointAt vs f.b)
  let c := supportPoint (pointAt vs f.c)
  let n := supportPoint (normal vs f)
  let nn := supportPoint (scale3 (-1) (normal vs f))
  SupportingFaces.checkRationalSupport (supportVertices vs) a b c n (SupportingFaces.dot n a) ||
    SupportingFaces.checkRationalSupport (supportVertices vs) a b c nn (SupportingFaces.dot nn a)
/-- Applies the strict supporting-plane test to every listed facet. -/ def checkAllSupports (vs : List Q3) (fs : List FacetLabel) : Bool := fs.all (strictSupport vs)
/-- Lists the three vertex-index pairs from each facet, keeping repeated occurrences. -/ def edgeOccurrences (fs : List FacetLabel) : List EdgeLabel :=
  fs.flatMap fun f => [(f.a,f.b),(f.a,f.c),(f.b,f.c)]
/-- Removes duplicate elements, keeping their last occurrences in the original order. -/ def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a::as => if a∈as then unique as else a::unique as
/-- Compares pairs of vertex indices in lexicographic order. -/ def edgeLE (e f : EdgeLabel) : Bool := decide (e.1<f.1 ∨ (e.1=f.1 ∧ e.2≤f.2))
/-- Lists all distinct facet edges in lexicographic order, fixing the order of bits in a mask. -/ def edgeLabels (fs : List FacetLabel) : List EdgeLabel := (unique (edgeOccurrences fs)).mergeSort edgeLE
/-- Lists the indices of facets containing both endpoints of an edge. -/ def incident (fs : List FacetLabel) (e : EdgeLabel) : List Nat := (List.range fs.length).filter fun i =>
    let f := fs.getD i ⟨0,0,0⟩
    containsVertex f e.1 && containsVertex f e.2
/-- Supplies the nonzero modulus needed to write corner indices as numerals in Fin 3. -/ theorem localCorner._proof_1 : NeZero (2+1 : Nat) := @Nat.instNeZeroSucc 2
attribute [local instance high] localCorner._proof_1
/-- Returns corner zero or one when the vertex matches the first or second label, and corner two otherwise. -/ def localCorner (f : FacetLabel) (v : Nat) : Fin 3 :=
  if v=f.a then 0 else if v=f.b then 1 else 2
-- Here the original proof starts a new file. Clear the elaborator’s local pattern cache
-- so that its generated list eliminators receive the same names in this single-file statement.
run_cmd Lean.modifyEnv fun env => Lean.Meta.sparseCasesOnCacheExt.modifyState env (fun _ => {})
/-- Builds an edge record from exactly two incident facets and locates both endpoints in each facet. -/ def makeEdge (fs : List FacetLabel) (e : EdgeLabel) : Option MaskAdapter.Edge :=
  match incident fs e with
  | [i,j] =>
      let f := fs.getD i ⟨0,0,0⟩
      let g := fs.getD j ⟨0,0,0⟩
      some ⟨i,j,localCorner f e.1,localCorner f e.2,localCorner g e.1,localCorner g e.2⟩
  | _ => none
/-- Applies a partial function to each element, succeeding precisely when every application succeeds. -/ def mapPartial {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a::as => do
      let b ← f a
      let bs ← mapPartial f as
      some (b::bs)
/-- Builds a triangle from its indexed spatial vertices and attaches the supplied doubled-area certificate. -/ def spatialFace (vs : List Q3) (f : FaceCode) : MaskAdapter.Face :=
  ⟨⟨pointAt vs f.a,pointAt vs f.b,pointAt vs f.c⟩,f.area.value⟩
/-- Recomputes the hull facets, checks their recorded order and supports, constructs the edge incidences and validates the resulting mesh. -/
def meshFromData (d : Data) : Option MaskAdapter.Mesh := do
  let vs := points d
  let fs ← hullFacets vs
  if fs=faceLabels d ∧ checkAllSupports vs fs=true then do
    let es ← mapPartial (makeEdge fs) (edgeLabels fs)
    let m : MaskAdapter.Mesh := ⟨d.faces.map (spatialFace vs),es⟩
    if MaskAdapter.checkMesh m then some m else none
  else none
/-- Decodes a complete CUN-v1 word and validates its geometric mesh. -/ def parseMesh (bits : Word) : Option MaskAdapter.Mesh := do
  let d ← parse bits
  meshFromData d
end ConvexUnfolding.BinaryTarget
namespace ConvexUnfolding.MachineCounting
open Complexity
open ConvexUnfolding.CountingBridge
/-- On every input the machine halts along each sequence of choices within the specified polynomial instruction budget. -/ def NMachineClock (M : NMachine) (c k : Nat) : Prop :=
  ∀ input choices : Word, choices.length = powerBound c k input.length →
    M.run choices M.start (Tape.ofInput input) ≠ none
/-- A function belongs to #P when it counts the accepting paths of one nondeterministic machine whose every branch halts within a uniform polynomial clock. -/
def InSharpP (f : Word → Nat) : Prop := ∃ M : NMachine, ∃ c k, NMachineClock M c k ∧
    ∀ input, f input = pathCount M (powerBound c k input.length) M.start (Tape.ofInput input)
end ConvexUnfolding.MachineCounting
namespace ConvexUnfolding.BinaryTarget
open CountingBridge
/-- Checks whether the mask gives a weak unfolding of the decoded mesh, rejecting invalid inputs. -/ def accepts (bits mask : Word) : Bool :=
  match parseMesh bits with
  | none => false
  | some m => MaskAdapter.check m mask
/-- Counts the genuine-edge masks accepted by the weak checker, assigning zero to invalid meshes. -/ def count (bits : Word) : Nat :=
  match parseMesh bits with
  | none => 0
  | some m => countWords m.edges.length (MaskAdapter.check m)
/-- The binary mesh words admitting at least one accepted weak unfolding mask. -/ def language : Complexity.Language := fun bits => ∃mask : Word, accepts bits mask=true
end ConvexUnfolding.BinaryTarget
namespace ConvexUnfolding.SectionI.Strong.StrongTarget
open ConvexUnfolding.CountingBridge ConvexUnfolding.MachineCounting
open ConvexUnfolding.BinaryTarget
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.SectionI.Strong.StrongTreeChecker
/-- Checks the mesh, the retained-edge traversal, and the strong planar contact conditions on the resulting face records. -/ def check (m : MaskAdapter.Mesh) (mask : List Bool) : Bool :=
  let r := MaskAdapter.traversal m mask
  MaskAdapter.checkMesh m && MaskAdapter.checkRoute m mask r &&
    StrongTreeChecker.check (MaskAdapter.records m r)
/-- Selects the failure or success branch of a mesh parse for strong acceptance and counting. -/ abbrev accepts.match_1.{u_1} (motive : Option MaskAdapter.Mesh → Sort u_1)
    (x : Option MaskAdapter.Mesh) (h₁ : Unit → motive none)
    (h₂ : ∀ m : MaskAdapter.Mesh, motive (some m)) : motive x :=
  @Option.casesOn MaskAdapter.Mesh (fun z => motive z) x (h₁ ()) (fun m => h₂ m)
/-- Accepts a binary input and edge mask when the mesh parses and passes the strong unfolding check. -/ def accepts (bits mask : Complexity.Word) : Bool :=
  accepts.match_1 (fun _ => Bool) (parseMesh bits) (fun _ => false) (fun m => check m mask)
/-- Counts strongly accepted masks of the genuine-edge length and returns zero on a failed mesh parse. -/ def count (bits : Complexity.Word) : Nat :=
  accepts.match_1 (fun _ => Nat) (parseMesh bits) (fun _ => 0) (fun m => countWords m.edges.length (check m))
/-- The language consists of binary inputs admitting at least one strongly accepted edge mask. -/ def language : Complexity.Language := fun bits => ∃mask : Complexity.Word, accepts bits mask=true
end ConvexUnfolding.SectionI.Strong.StrongTarget
namespace ConvexUnfolding.MachineCounting
open Complexity TargetRuntime.BinaryArithmetic
/-- Two polynomial-time word functions produce a single query and a positive binary factor such that the target count equals the factor times the source count on every input. -/
def MultiplicativePolyReduction (f g : Word → Nat) : Prop := ∃query factor : Word → Word,
    PolyTime query ∧ PolyTime factor ∧
    (∀x,0<value (factor x)) ∧
    ∀x,g (query x)=value (factor x)*f x
end ConvexUnfolding.MachineCounting
namespace ConvexUnfolding.FineGrained
open Complexity MachineCounting CountingBridge TargetRuntime.BinaryArithmetic SectionI SATEncoding
/-- The time bound has a polynomial bit-length factor and a factor `2^e`, where `e^q ≤ C (size+1)^p` with uniform constants. -/
def ScaledClock {α : Type u} (p q : Nat) (size bits time : α → Nat) : Prop :=
  ∃ A d C : Nat, ∀ x, ∃ e : Nat,
    time x ≤ A * (bits x + 1)^d * 2^e ∧ e^q ≤ C * (size x + 1)^p
/-- The two predicates on developed faces use weak interior disjointness or strong contact only along the glued parts. -/
inductive Variant where
  | weak | strong
deriving DecidableEq
/-- Maps a variant to the bit strings encoding a mesh with at least one accepted retained-edge mask. -/ def targetLanguage : Variant → Language
  | .weak => BinaryTarget.language
  | .strong => Strong.StrongTarget.language
/-- Maps a variant to its number of accepted labeled retained-edge masks on each input word. -/ def targetCount : Variant → Word → Nat
  | .weak => BinaryTarget.count
  | .strong => Strong.StrongTarget.count
/-- For every natural multiplier, that multiplier times the exponent is eventually at most the input length. -/
def SublinearExponent (f : Nat → Nat) : Prop :=
  ∀ k : Nat, ∃ threshold : Nat, ∀ n, threshold ≤ n → k * f n ≤ n
/-- On every input the transducer halts with flag true by the given clock and outputs the function value in canonical binary. -/
def CountsWithin (M : Machine) (f T : Word → Nat) : Prop :=
  ∀ x, ∃ t tape, t ≤ T x ∧ runInput M t x = some (true,tape) ∧
    Canonical tape.output ∧ value tape.output = f x
/-- The machine halts within the supplied fuel on this input and its Boolean result is true exactly for membership. -/
def DecidesAt (M : Machine) (L : Language) (x : Word) (t : Nat) : Prop :=
  ∃ b out, runInput M t x = some (b,out) ∧ (b = true ↔ L x)
/-- For bit length `L`, divides `A*(L+1)` by one plus its integer base-two logarithm, rounding down. -/
def bitRate (A L : Nat) := A*(L+1)/(L.log2+1)
/-- A CNF with declared variables, all literals in range, and at most three literal occurrences per clause. -/
structure Source3 where
  src : BinarySource.Source
  covers : Covers (List.range src.variables) src.clauses
  width : ∀ c ∈ src.clauses, c.length ≤ 3
namespace Source3
/-- The declared variable count plus the number of clauses, including empty clauses. -/ def size (s : Source3) := s.src.variables+s.src.clauses.length
/-- The complete binary source encoding of the covered width-three formula. -/ def word (s : Source3) := BinarySource.encode s.src
/-- The length in bits of the encoded formula. -/ def bits (s : Source3) := s.word.length
end Source3
/-- The number of faces of the parsed mesh, with zero assigned to a failed parse. -/ def faceCount (y : Word) : Nat := ((BinaryTarget.parseMesh y).map (fun m => m.faces.length)).getD 0
/-- One machine decides the target language for all bit strings within the given fixed-power clock class. -/
def TargetDecisionClock (v : Variant) (size : Word → Nat) (p q : Nat) : Prop :=
  ∃ M : Machine, ∃ time : Word → Nat,
    (∀ x, DecidesAt M (targetLanguage v) x (time x)) ∧ ScaledClock p q size List.length time
/-- One machine returns the target count on every word within the fixed-power clock class, allowing either halt flag and any binary representation. -/
def TargetCountingClock (v : Variant) (size : Word → Nat) (p q : Nat) : Prop :=
  ∃ M : Machine, ∃ clock : Word → Nat,
    (∀ x, ∃ t a u, t ≤ clock x ∧ runInput M t x = some (a,u) ∧ value u.output = targetCount v x) ∧
    ScaledClock p q size List.length clock
end ConvexUnfolding.FineGrained
namespace ConvexUnfolding.SectionJ.Assembly
open Complexity MachineCounting SectionI
/-- Weak interior-disjoint unfolding is NP-complete; counting labeled masks is
#P-complete under positive multiplicative single-query polynomial reductions. -/
theorem weak_classification :
    NPComplete BinaryTarget.language ∧ InSharpP BinaryTarget.count ∧
    ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f BinaryTarget.count := by
  sorry

/-- Strong simple-polygon unfolding has the same decision and counting classifications. -/
theorem strong_classification :
    NPComplete Strong.StrongTarget.language ∧ InSharpP Strong.StrongTarget.count ∧
    ∀ f : Word → Nat, InSharpP f → MultiplicativePolyReduction f Strong.StrongTarget.count := by
  sorry
end ConvexUnfolding.SectionJ.Assembly
open Complexity ConvexUnfolding ConvexUnfolding.SATEncoding ConvexUnfolding.FineGrained
namespace PalomarUnfolding

/-- A single machine decides Boolean satisfiability at the supplied variable/clause clock. -/
def SatisfiesWithin (f : Nat → Nat → Nat) : Prop := ∃ M : Machine, ∀ s : Source3, ∃ b tape,
    runInput M (f s.src.variables s.src.clauses.length) s.word = some (b,tape) ∧
    (b = true ↔ SAT.Satisfiable s.src.clauses)

/-- No fixed power saving in the sum of the variable and clause counts on width-three CNF. -/
def SATHard : Prop := ∀ p q : Nat, p < q → ¬ ∃ M : Machine, ∃ time : Source3 → Nat,
  (∀ s, ∃ b tape, runInput M (time s) s.word = some (b,tape) ∧ (b = true ↔ SAT.Satisfiable s.src.clauses)) ∧
  ScaledClock p q Source3.size Source3.bits time
/-- Under the stated 3-SAT hypothesis, neither decision nor exact counting admits a fixed face exponent `p/q < 1` with polynomial bit overhead. -/ theorem face_power (h : SATHard) (v : Variant) {p q : Nat} (hp : p < q) :
    (¬ TargetDecisionClock v faceCount p q) ∧ (¬ TargetCountingClock v faceCount p q) := by sorry
/-- Under the stated 3-SAT hypothesis, neither decision nor exact counting admits a fixed bit-length exponent `p/q < 1/3` with polynomial overhead. -/ theorem bit_power (h : SATHard) (v : Variant) {p q : Nat} (hp : 3*p < q) :
    (¬ TargetDecisionClock v List.length p q) ∧ (¬ TargetCountingClock v List.length p q) := by sorry
/-- For each variant, decision and canonical exact counting have single-tape algorithms with a common upper bound `2^(bitRate A L)` and a sublinear exponent. -/ theorem bit_upper (v : Variant) : ∃ (D N : Machine) (A : Nat), SublinearExponent (bitRate A) ∧
    (∀ x, DecidesAt D (targetLanguage v) x (2^(bitRate A x.length))) ∧
    CountsWithin N (targetCount v) (fun x => 2^(bitRate A x.length)) := by sorry
/-- Any jointly monotone face-and-bit clock for either unfolding decider yields the displayed 3-SAT clock in the numbers of variables and clauses. -/ theorem sat_profile : ∃ C, ∀ (v : Variant) (T : Nat → Nat → Nat),
    (∀ {a b c d : Nat}, a ≤ b → c ≤ d → T a c ≤ T b d) →
    ∀ solver : Machine, (∀ y mesh, BinaryTarget.parseMesh y = some mesh →
      DecidesAt solver (targetLanguage v) y (T mesh.faces.length y.length)) →
    ∃ c k, SatisfiesWithin (fun n m => powerBound c k (48*(n+m+1)*((n+m+2).log2+1)) +
      T (1828+12*n+108*m) (C*(n+m+1)^3*((n+m+2).log2+1)^2)) := by sorry
end PalomarUnfolding
