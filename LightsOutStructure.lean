import Std.Tactic.BVDecide

/-! Exact worst-case Lights Out distances on four fixed 4×4 boards.
Bit i is the cell at row i/4, column i%4, numbered from zero.
A press mask represents pressing its set bits once each. -/

namespace LightsOutStructure
abbrev Mask := BitVec 16
set_option trace.Elab.command false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def dist (a b : Nat) : Nat := (a - b) + (b - a)
def legal (hole i : Nat) : Bool := i < 16 && i != hole
def geometricColumn (hole i : Nat) : Mask :=
  if legal hole i then
    (List.range 16).foldl (fun acc j =>
      if legal hole j && dist (i / 4) (j / 4) + dist (i % 4) (j % 4) ≤ 1 then
        acc ||| (1#16 <<< j) else acc) 0
  else 0

def pick (p : Mask) (i : Nat) (c : Mask) : Mask :=
  if p.getLsbD i then c else 0

theorem pick_linear (p k : Mask) (i : Nat) (c : Mask) :
    pick (p ^^^ k) i c = pick p i c ^^^ pick k i c := by
  simp only [pick, BitVec.getLsbD_xor]
  cases p.getLsbD i <;> cases k.getLsbD i <;> simp

theorem masked_xor {p k m : Mask} (hp : p &&& m = p) (hk : k &&& m = k) :
    (p ^^^ k) &&& m = p ^^^ k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hpi := congrArg (fun u : Mask => u.getLsbD i) hp
  have hki := congrArg (fun u : Mask => u.getLsbD i) hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at *
  cases h : m.getLsbD i
  · rw [h, Bool.and_false] at hpi hki
    rw [← hpi, ← hki]
    rfl
  · rw [Bool.and_true]

def bit (b : Bool) : Nat := if b then 1 else 0
theorem bit_not (b : Bool) : bit b + bit (!b) = 1 := by cases b <;> decide

def weight (p : Mask) : Nat :=
  bit (p.getLsbD 0) +
  bit (p.getLsbD 1) +
  bit (p.getLsbD 2) +
  bit (p.getLsbD 3) +
  bit (p.getLsbD 4) +
  bit (p.getLsbD 5) +
  bit (p.getLsbD 6) +
  bit (p.getLsbD 7) +
  bit (p.getLsbD 8) +
  bit (p.getLsbD 9) +
  bit (p.getLsbD 10) +
  bit (p.getLsbD 11) +
  bit (p.getLsbD 12) +
  bit (p.getLsbD 13) +
  bit (p.getLsbD 14) +
  bit (p.getLsbD 15)

theorem some_le (k : Nat) (xs : List Nat) :
    xs.sum < (k + 1) * xs.length → ∃ w ∈ xs, w ≤ k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.mul_succ, List.mem_cons]
    intro h
    by_cases hx : x ≤ k
    · exact ⟨x, Or.inl rfl, hx⟩
    · obtain ⟨w,hw,hwk⟩ := ih (by omega)
      exact ⟨w, Or.inr hw, hwk⟩

/-- Exact maximum of the minimum number of distinct button presses over solvable patterns. -/
def ExactWorst (m : Mask) (effect : Mask → Mask) (n : Nat) : Prop :=
  (∀ p : Mask, p &&& m = p → ∃ q : Mask, q &&& m = q ∧ effect q = effect p ∧ weight q ≤ n) ∧
  (∃ p : Mask, p &&& m = p ∧
    ∀ q : Mask, q &&& m = q → effect q = effect p → n ≤ weight q)

def full (p : Mask) : Mask :=
  pick p 0 19#16 ^^^
  pick p 1 39#16 ^^^
  pick p 2 78#16 ^^^
  pick p 3 140#16 ^^^
  pick p 4 305#16 ^^^
  pick p 5 626#16 ^^^
  pick p 6 1252#16 ^^^
  pick p 7 2248#16 ^^^
  pick p 8 4880#16 ^^^
  pick p 9 10016#16 ^^^
  pick p 10 20032#16 ^^^
  pick p 11 35968#16 ^^^
  pick p 12 12544#16 ^^^
  pick p 13 29184#16 ^^^
  pick p 14 58368#16 ^^^
  pick p 15 51200#16

theorem full_rule (p : Mask) :
    full p = pick p 0 (geometricColumn 16 0) ^^^
    pick p 1 (geometricColumn 16 1) ^^^
    pick p 2 (geometricColumn 16 2) ^^^
    pick p 3 (geometricColumn 16 3) ^^^
    pick p 4 (geometricColumn 16 4) ^^^
    pick p 5 (geometricColumn 16 5) ^^^
    pick p 6 (geometricColumn 16 6) ^^^
    pick p 7 (geometricColumn 16 7) ^^^
    pick p 8 (geometricColumn 16 8) ^^^
    pick p 9 (geometricColumn 16 9) ^^^
    pick p 10 (geometricColumn 16 10) ^^^
    pick p 11 (geometricColumn 16 11) ^^^
    pick p 12 (geometricColumn 16 12) ^^^
    pick p 13 (geometricColumn 16 13) ^^^
    pick p 14 (geometricColumn 16 14) ^^^
    pick p 15 (geometricColumn 16 15) := rfl

theorem full_average_0 (p : Mask) (hb : p.getLsbD 13 = false) :
    ([weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 19997#16), weight (p ^^^ 23875#16), weight (p ^^^ 36007#16), weight (p ^^^ 40953#16), weight (p ^^^ 49850#16), weight (p ^^^ 53732#16)].sum) = 60 := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, weight, BitVec.getLsbD_xor,
    (show (0#16).getLsbD 0 = false from rfl),
    (show (0#16).getLsbD 1 = false from rfl),
    (show (0#16).getLsbD 2 = false from rfl),
    (show (0#16).getLsbD 3 = false from rfl),
    (show (0#16).getLsbD 4 = false from rfl),
    (show (0#16).getLsbD 5 = false from rfl),
    (show (0#16).getLsbD 6 = false from rfl),
    (show (0#16).getLsbD 7 = false from rfl),
    (show (0#16).getLsbD 8 = false from rfl),
    (show (0#16).getLsbD 9 = false from rfl),
    (show (0#16).getLsbD 10 = false from rfl),
    (show (0#16).getLsbD 11 = false from rfl),
    (show (0#16).getLsbD 12 = false from rfl),
    (show (0#16).getLsbD 13 = false from rfl),
    (show (0#16).getLsbD 14 = false from rfl),
    (show (0#16).getLsbD 15 = false from rfl),
    (show (4958#16).getLsbD 0 = false from rfl),
    (show (4958#16).getLsbD 1 = true from rfl),
    (show (4958#16).getLsbD 2 = true from rfl),
    (show (4958#16).getLsbD 3 = true from rfl),
    (show (4958#16).getLsbD 4 = true from rfl),
    (show (4958#16).getLsbD 5 = false from rfl),
    (show (4958#16).getLsbD 6 = true from rfl),
    (show (4958#16).getLsbD 7 = false from rfl),
    (show (4958#16).getLsbD 8 = true from rfl),
    (show (4958#16).getLsbD 9 = true from rfl),
    (show (4958#16).getLsbD 10 = false from rfl),
    (show (4958#16).getLsbD 11 = false from rfl),
    (show (4958#16).getLsbD 12 = true from rfl),
    (show (4958#16).getLsbD 13 = false from rfl),
    (show (4958#16).getLsbD 14 = false from rfl),
    (show (4958#16).getLsbD 15 = false from rfl),
    (show (19997#16).getLsbD 0 = true from rfl),
    (show (19997#16).getLsbD 1 = false from rfl),
    (show (19997#16).getLsbD 2 = true from rfl),
    (show (19997#16).getLsbD 3 = true from rfl),
    (show (19997#16).getLsbD 4 = true from rfl),
    (show (19997#16).getLsbD 5 = false from rfl),
    (show (19997#16).getLsbD 6 = false from rfl),
    (show (19997#16).getLsbD 7 = false from rfl),
    (show (19997#16).getLsbD 8 = false from rfl),
    (show (19997#16).getLsbD 9 = true from rfl),
    (show (19997#16).getLsbD 10 = true from rfl),
    (show (19997#16).getLsbD 11 = true from rfl),
    (show (19997#16).getLsbD 12 = false from rfl),
    (show (19997#16).getLsbD 13 = false from rfl),
    (show (19997#16).getLsbD 14 = true from rfl),
    (show (19997#16).getLsbD 15 = false from rfl),
    (show (23875#16).getLsbD 0 = true from rfl),
    (show (23875#16).getLsbD 1 = true from rfl),
    (show (23875#16).getLsbD 2 = false from rfl),
    (show (23875#16).getLsbD 3 = false from rfl),
    (show (23875#16).getLsbD 4 = false from rfl),
    (show (23875#16).getLsbD 5 = false from rfl),
    (show (23875#16).getLsbD 6 = true from rfl),
    (show (23875#16).getLsbD 7 = false from rfl),
    (show (23875#16).getLsbD 8 = true from rfl),
    (show (23875#16).getLsbD 9 = false from rfl),
    (show (23875#16).getLsbD 10 = true from rfl),
    (show (23875#16).getLsbD 11 = true from rfl),
    (show (23875#16).getLsbD 12 = true from rfl),
    (show (23875#16).getLsbD 13 = false from rfl),
    (show (23875#16).getLsbD 14 = true from rfl),
    (show (23875#16).getLsbD 15 = false from rfl),
    (show (36007#16).getLsbD 0 = true from rfl),
    (show (36007#16).getLsbD 1 = true from rfl),
    (show (36007#16).getLsbD 2 = true from rfl),
    (show (36007#16).getLsbD 3 = false from rfl),
    (show (36007#16).getLsbD 4 = false from rfl),
    (show (36007#16).getLsbD 5 = true from rfl),
    (show (36007#16).getLsbD 6 = false from rfl),
    (show (36007#16).getLsbD 7 = true from rfl),
    (show (36007#16).getLsbD 8 = false from rfl),
    (show (36007#16).getLsbD 9 = false from rfl),
    (show (36007#16).getLsbD 10 = true from rfl),
    (show (36007#16).getLsbD 11 = true from rfl),
    (show (36007#16).getLsbD 12 = false from rfl),
    (show (36007#16).getLsbD 13 = false from rfl),
    (show (36007#16).getLsbD 14 = false from rfl),
    (show (36007#16).getLsbD 15 = true from rfl),
    (show (40953#16).getLsbD 0 = true from rfl),
    (show (40953#16).getLsbD 1 = false from rfl),
    (show (40953#16).getLsbD 2 = false from rfl),
    (show (40953#16).getLsbD 3 = true from rfl),
    (show (40953#16).getLsbD 4 = true from rfl),
    (show (40953#16).getLsbD 5 = true from rfl),
    (show (40953#16).getLsbD 6 = true from rfl),
    (show (40953#16).getLsbD 7 = true from rfl),
    (show (40953#16).getLsbD 8 = true from rfl),
    (show (40953#16).getLsbD 9 = true from rfl),
    (show (40953#16).getLsbD 10 = true from rfl),
    (show (40953#16).getLsbD 11 = true from rfl),
    (show (40953#16).getLsbD 12 = true from rfl),
    (show (40953#16).getLsbD 13 = false from rfl),
    (show (40953#16).getLsbD 14 = false from rfl),
    (show (40953#16).getLsbD 15 = true from rfl),
    (show (49850#16).getLsbD 0 = false from rfl),
    (show (49850#16).getLsbD 1 = true from rfl),
    (show (49850#16).getLsbD 2 = false from rfl),
    (show (49850#16).getLsbD 3 = true from rfl),
    (show (49850#16).getLsbD 4 = true from rfl),
    (show (49850#16).getLsbD 5 = true from rfl),
    (show (49850#16).getLsbD 6 = false from rfl),
    (show (49850#16).getLsbD 7 = true from rfl),
    (show (49850#16).getLsbD 8 = false from rfl),
    (show (49850#16).getLsbD 9 = true from rfl),
    (show (49850#16).getLsbD 10 = false from rfl),
    (show (49850#16).getLsbD 11 = false from rfl),
    (show (49850#16).getLsbD 12 = false from rfl),
    (show (49850#16).getLsbD 13 = false from rfl),
    (show (49850#16).getLsbD 14 = true from rfl),
    (show (49850#16).getLsbD 15 = true from rfl),
    (show (53732#16).getLsbD 0 = false from rfl),
    (show (53732#16).getLsbD 1 = false from rfl),
    (show (53732#16).getLsbD 2 = true from rfl),
    (show (53732#16).getLsbD 3 = false from rfl),
    (show (53732#16).getLsbD 4 = false from rfl),
    (show (53732#16).getLsbD 5 = true from rfl),
    (show (53732#16).getLsbD 6 = true from rfl),
    (show (53732#16).getLsbD 7 = true from rfl),
    (show (53732#16).getLsbD 8 = true from rfl),
    (show (53732#16).getLsbD 9 = false from rfl),
    (show (53732#16).getLsbD 10 = false from rfl),
    (show (53732#16).getLsbD 11 = false from rfl),
    (show (53732#16).getLsbD 12 = true from rfl),
    (show (53732#16).getLsbD 13 = false from rfl),
    (show (53732#16).getLsbD 14 = true from rfl),
    (show (53732#16).getLsbD 15 = true from rfl),
    Bool.xor_false, Bool.xor_true]
  simp only [hb, Bool.not_true, Bool.not_false]
  have h0 := bit_not (p.getLsbD 0)
  have h1 := bit_not (p.getLsbD 1)
  have h2 := bit_not (p.getLsbD 2)
  have h3 := bit_not (p.getLsbD 3)
  have h4 := bit_not (p.getLsbD 4)
  have h5 := bit_not (p.getLsbD 5)
  have h6 := bit_not (p.getLsbD 6)
  have h7 := bit_not (p.getLsbD 7)
  have h8 := bit_not (p.getLsbD 8)
  have h9 := bit_not (p.getLsbD 9)
  have h10 := bit_not (p.getLsbD 10)
  have h11 := bit_not (p.getLsbD 11)
  have h12 := bit_not (p.getLsbD 12)
  have h13 := bit_not (p.getLsbD 13)
  have h14 := bit_not (p.getLsbD 14)
  have h15 := bit_not (p.getLsbD 15)
  have hs : bit (p.getLsbD 13) = 0 := by rw [hb]; rfl
  have hn : bit (!(p.getLsbD 13)) = 1 := by rw [hb]; rfl
  have hz : bit false = 0 := rfl
  have ho : bit true = 1 := rfl
  simp only [hz, ho] at *
  omega

theorem full_average_1 (p : Mask) (hb : p.getLsbD 13 = true) :
    ([weight (p ^^^ 10123#16), weight (p ^^^ 13525#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16), weight (p ^^^ 43820#16), weight (p ^^^ 47218#16), weight (p ^^^ 58673#16), weight (p ^^^ 63087#16)].sum) = 60 := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, weight, BitVec.getLsbD_xor,
    (show (10123#16).getLsbD 0 = true from rfl),
    (show (10123#16).getLsbD 1 = true from rfl),
    (show (10123#16).getLsbD 2 = false from rfl),
    (show (10123#16).getLsbD 3 = true from rfl),
    (show (10123#16).getLsbD 4 = false from rfl),
    (show (10123#16).getLsbD 5 = false from rfl),
    (show (10123#16).getLsbD 6 = false from rfl),
    (show (10123#16).getLsbD 7 = true from rfl),
    (show (10123#16).getLsbD 8 = true from rfl),
    (show (10123#16).getLsbD 9 = true from rfl),
    (show (10123#16).getLsbD 10 = true from rfl),
    (show (10123#16).getLsbD 11 = false from rfl),
    (show (10123#16).getLsbD 12 = false from rfl),
    (show (10123#16).getLsbD 13 = true from rfl),
    (show (10123#16).getLsbD 14 = false from rfl),
    (show (10123#16).getLsbD 15 = false from rfl),
    (show (13525#16).getLsbD 0 = true from rfl),
    (show (13525#16).getLsbD 1 = false from rfl),
    (show (13525#16).getLsbD 2 = true from rfl),
    (show (13525#16).getLsbD 3 = false from rfl),
    (show (13525#16).getLsbD 4 = true from rfl),
    (show (13525#16).getLsbD 5 = false from rfl),
    (show (13525#16).getLsbD 6 = true from rfl),
    (show (13525#16).getLsbD 7 = true from rfl),
    (show (13525#16).getLsbD 8 = false from rfl),
    (show (13525#16).getLsbD 9 = false from rfl),
    (show (13525#16).getLsbD 10 = true from rfl),
    (show (13525#16).getLsbD 11 = false from rfl),
    (show (13525#16).getLsbD 12 = true from rfl),
    (show (13525#16).getLsbD 13 = true from rfl),
    (show (13525#16).getLsbD 14 = false from rfl),
    (show (13525#16).getLsbD 15 = false from rfl),
    (show (27030#16).getLsbD 0 = false from rfl),
    (show (27030#16).getLsbD 1 = true from rfl),
    (show (27030#16).getLsbD 2 = true from rfl),
    (show (27030#16).getLsbD 3 = false from rfl),
    (show (27030#16).getLsbD 4 = true from rfl),
    (show (27030#16).getLsbD 5 = false from rfl),
    (show (27030#16).getLsbD 6 = false from rfl),
    (show (27030#16).getLsbD 7 = true from rfl),
    (show (27030#16).getLsbD 8 = true from rfl),
    (show (27030#16).getLsbD 9 = false from rfl),
    (show (27030#16).getLsbD 10 = false from rfl),
    (show (27030#16).getLsbD 11 = true from rfl),
    (show (27030#16).getLsbD 12 = false from rfl),
    (show (27030#16).getLsbD 13 = true from rfl),
    (show (27030#16).getLsbD 14 = true from rfl),
    (show (27030#16).getLsbD 15 = false from rfl),
    (show (31432#16).getLsbD 0 = false from rfl),
    (show (31432#16).getLsbD 1 = false from rfl),
    (show (31432#16).getLsbD 2 = false from rfl),
    (show (31432#16).getLsbD 3 = true from rfl),
    (show (31432#16).getLsbD 4 = false from rfl),
    (show (31432#16).getLsbD 5 = false from rfl),
    (show (31432#16).getLsbD 6 = true from rfl),
    (show (31432#16).getLsbD 7 = true from rfl),
    (show (31432#16).getLsbD 8 = false from rfl),
    (show (31432#16).getLsbD 9 = true from rfl),
    (show (31432#16).getLsbD 10 = false from rfl),
    (show (31432#16).getLsbD 11 = true from rfl),
    (show (31432#16).getLsbD 12 = true from rfl),
    (show (31432#16).getLsbD 13 = true from rfl),
    (show (31432#16).getLsbD 14 = true from rfl),
    (show (31432#16).getLsbD 15 = false from rfl),
    (show (43820#16).getLsbD 0 = false from rfl),
    (show (43820#16).getLsbD 1 = false from rfl),
    (show (43820#16).getLsbD 2 = true from rfl),
    (show (43820#16).getLsbD 3 = true from rfl),
    (show (43820#16).getLsbD 4 = false from rfl),
    (show (43820#16).getLsbD 5 = true from rfl),
    (show (43820#16).getLsbD 6 = false from rfl),
    (show (43820#16).getLsbD 7 = false from rfl),
    (show (43820#16).getLsbD 8 = true from rfl),
    (show (43820#16).getLsbD 9 = true from rfl),
    (show (43820#16).getLsbD 10 = false from rfl),
    (show (43820#16).getLsbD 11 = true from rfl),
    (show (43820#16).getLsbD 12 = false from rfl),
    (show (43820#16).getLsbD 13 = true from rfl),
    (show (43820#16).getLsbD 14 = false from rfl),
    (show (43820#16).getLsbD 15 = true from rfl),
    (show (47218#16).getLsbD 0 = false from rfl),
    (show (47218#16).getLsbD 1 = true from rfl),
    (show (47218#16).getLsbD 2 = false from rfl),
    (show (47218#16).getLsbD 3 = false from rfl),
    (show (47218#16).getLsbD 4 = true from rfl),
    (show (47218#16).getLsbD 5 = true from rfl),
    (show (47218#16).getLsbD 6 = true from rfl),
    (show (47218#16).getLsbD 7 = false from rfl),
    (show (47218#16).getLsbD 8 = false from rfl),
    (show (47218#16).getLsbD 9 = false from rfl),
    (show (47218#16).getLsbD 10 = false from rfl),
    (show (47218#16).getLsbD 11 = true from rfl),
    (show (47218#16).getLsbD 12 = true from rfl),
    (show (47218#16).getLsbD 13 = true from rfl),
    (show (47218#16).getLsbD 14 = false from rfl),
    (show (47218#16).getLsbD 15 = true from rfl),
    (show (58673#16).getLsbD 0 = true from rfl),
    (show (58673#16).getLsbD 1 = false from rfl),
    (show (58673#16).getLsbD 2 = false from rfl),
    (show (58673#16).getLsbD 3 = false from rfl),
    (show (58673#16).getLsbD 4 = true from rfl),
    (show (58673#16).getLsbD 5 = true from rfl),
    (show (58673#16).getLsbD 6 = false from rfl),
    (show (58673#16).getLsbD 7 = false from rfl),
    (show (58673#16).getLsbD 8 = true from rfl),
    (show (58673#16).getLsbD 9 = false from rfl),
    (show (58673#16).getLsbD 10 = true from rfl),
    (show (58673#16).getLsbD 11 = false from rfl),
    (show (58673#16).getLsbD 12 = false from rfl),
    (show (58673#16).getLsbD 13 = true from rfl),
    (show (58673#16).getLsbD 14 = true from rfl),
    (show (58673#16).getLsbD 15 = true from rfl),
    (show (63087#16).getLsbD 0 = true from rfl),
    (show (63087#16).getLsbD 1 = true from rfl),
    (show (63087#16).getLsbD 2 = true from rfl),
    (show (63087#16).getLsbD 3 = true from rfl),
    (show (63087#16).getLsbD 4 = false from rfl),
    (show (63087#16).getLsbD 5 = true from rfl),
    (show (63087#16).getLsbD 6 = true from rfl),
    (show (63087#16).getLsbD 7 = false from rfl),
    (show (63087#16).getLsbD 8 = false from rfl),
    (show (63087#16).getLsbD 9 = true from rfl),
    (show (63087#16).getLsbD 10 = true from rfl),
    (show (63087#16).getLsbD 11 = false from rfl),
    (show (63087#16).getLsbD 12 = true from rfl),
    (show (63087#16).getLsbD 13 = true from rfl),
    (show (63087#16).getLsbD 14 = true from rfl),
    (show (63087#16).getLsbD 15 = true from rfl),
    Bool.xor_false, Bool.xor_true]
  simp only [hb, Bool.not_true, Bool.not_false]
  have h0 := bit_not (p.getLsbD 0)
  have h1 := bit_not (p.getLsbD 1)
  have h2 := bit_not (p.getLsbD 2)
  have h3 := bit_not (p.getLsbD 3)
  have h4 := bit_not (p.getLsbD 4)
  have h5 := bit_not (p.getLsbD 5)
  have h6 := bit_not (p.getLsbD 6)
  have h7 := bit_not (p.getLsbD 7)
  have h8 := bit_not (p.getLsbD 8)
  have h9 := bit_not (p.getLsbD 9)
  have h10 := bit_not (p.getLsbD 10)
  have h11 := bit_not (p.getLsbD 11)
  have h12 := bit_not (p.getLsbD 12)
  have h13 := bit_not (p.getLsbD 13)
  have h14 := bit_not (p.getLsbD 14)
  have h15 := bit_not (p.getLsbD 15)
  have hs : bit (p.getLsbD 13) = 1 := by rw [hb]; rfl
  have hn : bit (!(p.getLsbD 13)) = 0 := by rw [hb]; rfl
  have hz : bit false = 0 := rfl
  have ho : bit true = 1 := rfl
  simp only [hz, ho] at *
  omega

theorem full_upper_check (p : Mask) (hp : p &&& 65535#16 = p) :
    weight (p ^^^ 0#16) ≤ 7 ∨
    weight (p ^^^ 4958#16) ≤ 7 ∨
    weight (p ^^^ 10123#16) ≤ 7 ∨
    weight (p ^^^ 13525#16) ≤ 7 ∨
    weight (p ^^^ 19997#16) ≤ 7 ∨
    weight (p ^^^ 23875#16) ≤ 7 ∨
    weight (p ^^^ 27030#16) ≤ 7 ∨
    weight (p ^^^ 31432#16) ≤ 7 ∨
    weight (p ^^^ 36007#16) ≤ 7 ∨
    weight (p ^^^ 40953#16) ≤ 7 ∨
    weight (p ^^^ 43820#16) ≤ 7 ∨
    weight (p ^^^ 47218#16) ≤ 7 ∨
    weight (p ^^^ 49850#16) ≤ 7 ∨
    weight (p ^^^ 53732#16) ≤ 7 ∨
    weight (p ^^^ 58673#16) ≤ 7 ∨
    weight (p ^^^ 63087#16) ≤ 7 := by
  cases hb : p.getLsbD 13
  · have hav := full_average_0 p hb
    have hm : [weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 19997#16), weight (p ^^^ 23875#16), weight (p ^^^ 36007#16), weight (p ^^^ 40953#16), weight (p ^^^ 49850#16), weight (p ^^^ 53732#16)].sum < 64 := by
      omega
    obtain ⟨w,hw,hwk⟩ := some_le 7 _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl hwk
      | exact Or.inr (Or.inl hwk)
      | exact Or.inr (Or.inr (Or.inl hwk))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hwk)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hwk)))))))))))))))
  · have hav := full_average_1 p hb
    have hm : [weight (p ^^^ 10123#16), weight (p ^^^ 13525#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16), weight (p ^^^ 43820#16), weight (p ^^^ 47218#16), weight (p ^^^ 58673#16), weight (p ^^^ 63087#16)].sum < 64 := by
      omega
    obtain ⟨w,hw,hwk⟩ := some_le 7 _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl hwk
      | exact Or.inr (Or.inl hwk)
      | exact Or.inr (Or.inr (Or.inl hwk))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hwk)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))))))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hwk)))))))))))))))

theorem full_linear (p k : Mask) : full (p ^^^ k) = full p ^^^ full k := by
  simp only [full, pick_linear]
  ac_rfl


def corner (p : Mask) : Mask :=
  pick p 1 38#16 ^^^
  pick p 2 78#16 ^^^
  pick p 3 140#16 ^^^
  pick p 4 304#16 ^^^
  pick p 5 626#16 ^^^
  pick p 6 1252#16 ^^^
  pick p 7 2248#16 ^^^
  pick p 8 4880#16 ^^^
  pick p 9 10016#16 ^^^
  pick p 10 20032#16 ^^^
  pick p 11 35968#16 ^^^
  pick p 12 12544#16 ^^^
  pick p 13 29184#16 ^^^
  pick p 14 58368#16 ^^^
  pick p 15 51200#16

theorem corner_rule (p : Mask) :
    corner p = pick p 1 (geometricColumn 0 1) ^^^
    pick p 2 (geometricColumn 0 2) ^^^
    pick p 3 (geometricColumn 0 3) ^^^
    pick p 4 (geometricColumn 0 4) ^^^
    pick p 5 (geometricColumn 0 5) ^^^
    pick p 6 (geometricColumn 0 6) ^^^
    pick p 7 (geometricColumn 0 7) ^^^
    pick p 8 (geometricColumn 0 8) ^^^
    pick p 9 (geometricColumn 0 9) ^^^
    pick p 10 (geometricColumn 0 10) ^^^
    pick p 11 (geometricColumn 0 11) ^^^
    pick p 12 (geometricColumn 0 12) ^^^
    pick p 13 (geometricColumn 0 13) ^^^
    pick p 14 (geometricColumn 0 14) ^^^
    pick p 15 (geometricColumn 0 15) := rfl

theorem corner_average_0 (p : Mask) (hh : p.getLsbD 0 = false) :
    ([weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16), weight (p ^^^ 43820#16), weight (p ^^^ 47218#16), weight (p ^^^ 49850#16), weight (p ^^^ 53732#16)].sum) = 56 + 8 * bit (p.getLsbD 10) := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, weight, BitVec.getLsbD_xor,
    (show (0#16).getLsbD 0 = false from rfl),
    (show (0#16).getLsbD 1 = false from rfl),
    (show (0#16).getLsbD 2 = false from rfl),
    (show (0#16).getLsbD 3 = false from rfl),
    (show (0#16).getLsbD 4 = false from rfl),
    (show (0#16).getLsbD 5 = false from rfl),
    (show (0#16).getLsbD 6 = false from rfl),
    (show (0#16).getLsbD 7 = false from rfl),
    (show (0#16).getLsbD 8 = false from rfl),
    (show (0#16).getLsbD 9 = false from rfl),
    (show (0#16).getLsbD 10 = false from rfl),
    (show (0#16).getLsbD 11 = false from rfl),
    (show (0#16).getLsbD 12 = false from rfl),
    (show (0#16).getLsbD 13 = false from rfl),
    (show (0#16).getLsbD 14 = false from rfl),
    (show (0#16).getLsbD 15 = false from rfl),
    (show (4958#16).getLsbD 0 = false from rfl),
    (show (4958#16).getLsbD 1 = true from rfl),
    (show (4958#16).getLsbD 2 = true from rfl),
    (show (4958#16).getLsbD 3 = true from rfl),
    (show (4958#16).getLsbD 4 = true from rfl),
    (show (4958#16).getLsbD 5 = false from rfl),
    (show (4958#16).getLsbD 6 = true from rfl),
    (show (4958#16).getLsbD 7 = false from rfl),
    (show (4958#16).getLsbD 8 = true from rfl),
    (show (4958#16).getLsbD 9 = true from rfl),
    (show (4958#16).getLsbD 10 = false from rfl),
    (show (4958#16).getLsbD 11 = false from rfl),
    (show (4958#16).getLsbD 12 = true from rfl),
    (show (4958#16).getLsbD 13 = false from rfl),
    (show (4958#16).getLsbD 14 = false from rfl),
    (show (4958#16).getLsbD 15 = false from rfl),
    (show (27030#16).getLsbD 0 = false from rfl),
    (show (27030#16).getLsbD 1 = true from rfl),
    (show (27030#16).getLsbD 2 = true from rfl),
    (show (27030#16).getLsbD 3 = false from rfl),
    (show (27030#16).getLsbD 4 = true from rfl),
    (show (27030#16).getLsbD 5 = false from rfl),
    (show (27030#16).getLsbD 6 = false from rfl),
    (show (27030#16).getLsbD 7 = true from rfl),
    (show (27030#16).getLsbD 8 = true from rfl),
    (show (27030#16).getLsbD 9 = false from rfl),
    (show (27030#16).getLsbD 10 = false from rfl),
    (show (27030#16).getLsbD 11 = true from rfl),
    (show (27030#16).getLsbD 12 = false from rfl),
    (show (27030#16).getLsbD 13 = true from rfl),
    (show (27030#16).getLsbD 14 = true from rfl),
    (show (27030#16).getLsbD 15 = false from rfl),
    (show (31432#16).getLsbD 0 = false from rfl),
    (show (31432#16).getLsbD 1 = false from rfl),
    (show (31432#16).getLsbD 2 = false from rfl),
    (show (31432#16).getLsbD 3 = true from rfl),
    (show (31432#16).getLsbD 4 = false from rfl),
    (show (31432#16).getLsbD 5 = false from rfl),
    (show (31432#16).getLsbD 6 = true from rfl),
    (show (31432#16).getLsbD 7 = true from rfl),
    (show (31432#16).getLsbD 8 = false from rfl),
    (show (31432#16).getLsbD 9 = true from rfl),
    (show (31432#16).getLsbD 10 = false from rfl),
    (show (31432#16).getLsbD 11 = true from rfl),
    (show (31432#16).getLsbD 12 = true from rfl),
    (show (31432#16).getLsbD 13 = true from rfl),
    (show (31432#16).getLsbD 14 = true from rfl),
    (show (31432#16).getLsbD 15 = false from rfl),
    (show (43820#16).getLsbD 0 = false from rfl),
    (show (43820#16).getLsbD 1 = false from rfl),
    (show (43820#16).getLsbD 2 = true from rfl),
    (show (43820#16).getLsbD 3 = true from rfl),
    (show (43820#16).getLsbD 4 = false from rfl),
    (show (43820#16).getLsbD 5 = true from rfl),
    (show (43820#16).getLsbD 6 = false from rfl),
    (show (43820#16).getLsbD 7 = false from rfl),
    (show (43820#16).getLsbD 8 = true from rfl),
    (show (43820#16).getLsbD 9 = true from rfl),
    (show (43820#16).getLsbD 10 = false from rfl),
    (show (43820#16).getLsbD 11 = true from rfl),
    (show (43820#16).getLsbD 12 = false from rfl),
    (show (43820#16).getLsbD 13 = true from rfl),
    (show (43820#16).getLsbD 14 = false from rfl),
    (show (43820#16).getLsbD 15 = true from rfl),
    (show (47218#16).getLsbD 0 = false from rfl),
    (show (47218#16).getLsbD 1 = true from rfl),
    (show (47218#16).getLsbD 2 = false from rfl),
    (show (47218#16).getLsbD 3 = false from rfl),
    (show (47218#16).getLsbD 4 = true from rfl),
    (show (47218#16).getLsbD 5 = true from rfl),
    (show (47218#16).getLsbD 6 = true from rfl),
    (show (47218#16).getLsbD 7 = false from rfl),
    (show (47218#16).getLsbD 8 = false from rfl),
    (show (47218#16).getLsbD 9 = false from rfl),
    (show (47218#16).getLsbD 10 = false from rfl),
    (show (47218#16).getLsbD 11 = true from rfl),
    (show (47218#16).getLsbD 12 = true from rfl),
    (show (47218#16).getLsbD 13 = true from rfl),
    (show (47218#16).getLsbD 14 = false from rfl),
    (show (47218#16).getLsbD 15 = true from rfl),
    (show (49850#16).getLsbD 0 = false from rfl),
    (show (49850#16).getLsbD 1 = true from rfl),
    (show (49850#16).getLsbD 2 = false from rfl),
    (show (49850#16).getLsbD 3 = true from rfl),
    (show (49850#16).getLsbD 4 = true from rfl),
    (show (49850#16).getLsbD 5 = true from rfl),
    (show (49850#16).getLsbD 6 = false from rfl),
    (show (49850#16).getLsbD 7 = true from rfl),
    (show (49850#16).getLsbD 8 = false from rfl),
    (show (49850#16).getLsbD 9 = true from rfl),
    (show (49850#16).getLsbD 10 = false from rfl),
    (show (49850#16).getLsbD 11 = false from rfl),
    (show (49850#16).getLsbD 12 = false from rfl),
    (show (49850#16).getLsbD 13 = false from rfl),
    (show (49850#16).getLsbD 14 = true from rfl),
    (show (49850#16).getLsbD 15 = true from rfl),
    (show (53732#16).getLsbD 0 = false from rfl),
    (show (53732#16).getLsbD 1 = false from rfl),
    (show (53732#16).getLsbD 2 = true from rfl),
    (show (53732#16).getLsbD 3 = false from rfl),
    (show (53732#16).getLsbD 4 = false from rfl),
    (show (53732#16).getLsbD 5 = true from rfl),
    (show (53732#16).getLsbD 6 = true from rfl),
    (show (53732#16).getLsbD 7 = true from rfl),
    (show (53732#16).getLsbD 8 = true from rfl),
    (show (53732#16).getLsbD 9 = false from rfl),
    (show (53732#16).getLsbD 10 = false from rfl),
    (show (53732#16).getLsbD 11 = false from rfl),
    (show (53732#16).getLsbD 12 = true from rfl),
    (show (53732#16).getLsbD 13 = false from rfl),
    (show (53732#16).getLsbD 14 = true from rfl),
    (show (53732#16).getLsbD 15 = true from rfl),
    Bool.xor_false, Bool.xor_true]
  simp only [hh, Bool.not_true, Bool.not_false]
  have h0 := bit_not (p.getLsbD 0)
  have h1 := bit_not (p.getLsbD 1)
  have h2 := bit_not (p.getLsbD 2)
  have h3 := bit_not (p.getLsbD 3)
  have h4 := bit_not (p.getLsbD 4)
  have h5 := bit_not (p.getLsbD 5)
  have h6 := bit_not (p.getLsbD 6)
  have h7 := bit_not (p.getLsbD 7)
  have h8 := bit_not (p.getLsbD 8)
  have h9 := bit_not (p.getLsbD 9)
  have h10 := bit_not (p.getLsbD 10)
  have h11 := bit_not (p.getLsbD 11)
  have h12 := bit_not (p.getLsbD 12)
  have h13 := bit_not (p.getLsbD 13)
  have h14 := bit_not (p.getLsbD 14)
  have h15 := bit_not (p.getLsbD 15)
  have hs : bit (p.getLsbD 0) = 0 := by rw [hh]; rfl
  have hz : bit false = 0 := rfl
  have ho : bit true = 1 := rfl
  simp only [hz, ho] at *
  omega

theorem corner_upper_check (p : Mask) (hp : p &&& 65534#16 = p) :
    weight (p ^^^ 0#16) ≤ 8 ∨
    weight (p ^^^ 4958#16) ≤ 8 ∨
    weight (p ^^^ 27030#16) ≤ 8 ∨
    weight (p ^^^ 31432#16) ≤ 8 ∨
    weight (p ^^^ 43820#16) ≤ 8 ∨
    weight (p ^^^ 47218#16) ≤ 8 ∨
    weight (p ^^^ 49850#16) ≤ 8 ∨
    weight (p ^^^ 53732#16) ≤ 8 := by
  have hh : p.getLsbD 0 = false := by
    have h := congrArg (fun x : Mask => x.getLsbD 0) hp
    simp only [BitVec.getLsbD_and] at h
    have hm : (65534#16).getLsbD 0 = false := rfl
    rw [hm, Bool.and_false] at h
    exact h.symm
  · have hav := corner_average_0 p hh
    have hm : [weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16), weight (p ^^^ 43820#16), weight (p ^^^ 47218#16), weight (p ^^^ 49850#16), weight (p ^^^ 53732#16)].sum < 72 := by
      have hb : bit (p.getLsbD 10) ≤ 1 := by unfold bit; split <;> decide
      omega
    obtain ⟨w,hw,hwk⟩ := some_le 8 _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl hwk
      | exact Or.inr (Or.inl hwk)
      | exact Or.inr (Or.inr (Or.inl hwk))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hwk)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hwk)))))))

theorem corner_linear (p k : Mask) : corner (p ^^^ k) = corner p ^^^ corner k := by
  simp only [corner, pick_linear]
  ac_rfl


def edge (p : Mask) : Mask :=
  pick p 0 17#16 ^^^
  pick p 2 76#16 ^^^
  pick p 3 140#16 ^^^
  pick p 4 305#16 ^^^
  pick p 5 624#16 ^^^
  pick p 6 1252#16 ^^^
  pick p 7 2248#16 ^^^
  pick p 8 4880#16 ^^^
  pick p 9 10016#16 ^^^
  pick p 10 20032#16 ^^^
  pick p 11 35968#16 ^^^
  pick p 12 12544#16 ^^^
  pick p 13 29184#16 ^^^
  pick p 14 58368#16 ^^^
  pick p 15 51200#16

theorem edge_rule (p : Mask) :
    edge p = pick p 0 (geometricColumn 1 0) ^^^
    pick p 2 (geometricColumn 1 2) ^^^
    pick p 3 (geometricColumn 1 3) ^^^
    pick p 4 (geometricColumn 1 4) ^^^
    pick p 5 (geometricColumn 1 5) ^^^
    pick p 6 (geometricColumn 1 6) ^^^
    pick p 7 (geometricColumn 1 7) ^^^
    pick p 8 (geometricColumn 1 8) ^^^
    pick p 9 (geometricColumn 1 9) ^^^
    pick p 10 (geometricColumn 1 10) ^^^
    pick p 11 (geometricColumn 1 11) ^^^
    pick p 12 (geometricColumn 1 12) ^^^
    pick p 13 (geometricColumn 1 13) ^^^
    pick p 14 (geometricColumn 1 14) ^^^
    pick p 15 (geometricColumn 1 15) := rfl

theorem edge_average_0 (p : Mask) (hh : p.getLsbD 1 = false) :
    ([weight (p ^^^ 0#16), weight (p ^^^ 13525#16), weight (p ^^^ 19997#16), weight (p ^^^ 31432#16), weight (p ^^^ 40953#16), weight (p ^^^ 43820#16), weight (p ^^^ 53732#16), weight (p ^^^ 58673#16)].sum) = 60 := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, weight, BitVec.getLsbD_xor,
    (show (0#16).getLsbD 0 = false from rfl),
    (show (0#16).getLsbD 1 = false from rfl),
    (show (0#16).getLsbD 2 = false from rfl),
    (show (0#16).getLsbD 3 = false from rfl),
    (show (0#16).getLsbD 4 = false from rfl),
    (show (0#16).getLsbD 5 = false from rfl),
    (show (0#16).getLsbD 6 = false from rfl),
    (show (0#16).getLsbD 7 = false from rfl),
    (show (0#16).getLsbD 8 = false from rfl),
    (show (0#16).getLsbD 9 = false from rfl),
    (show (0#16).getLsbD 10 = false from rfl),
    (show (0#16).getLsbD 11 = false from rfl),
    (show (0#16).getLsbD 12 = false from rfl),
    (show (0#16).getLsbD 13 = false from rfl),
    (show (0#16).getLsbD 14 = false from rfl),
    (show (0#16).getLsbD 15 = false from rfl),
    (show (13525#16).getLsbD 0 = true from rfl),
    (show (13525#16).getLsbD 1 = false from rfl),
    (show (13525#16).getLsbD 2 = true from rfl),
    (show (13525#16).getLsbD 3 = false from rfl),
    (show (13525#16).getLsbD 4 = true from rfl),
    (show (13525#16).getLsbD 5 = false from rfl),
    (show (13525#16).getLsbD 6 = true from rfl),
    (show (13525#16).getLsbD 7 = true from rfl),
    (show (13525#16).getLsbD 8 = false from rfl),
    (show (13525#16).getLsbD 9 = false from rfl),
    (show (13525#16).getLsbD 10 = true from rfl),
    (show (13525#16).getLsbD 11 = false from rfl),
    (show (13525#16).getLsbD 12 = true from rfl),
    (show (13525#16).getLsbD 13 = true from rfl),
    (show (13525#16).getLsbD 14 = false from rfl),
    (show (13525#16).getLsbD 15 = false from rfl),
    (show (19997#16).getLsbD 0 = true from rfl),
    (show (19997#16).getLsbD 1 = false from rfl),
    (show (19997#16).getLsbD 2 = true from rfl),
    (show (19997#16).getLsbD 3 = true from rfl),
    (show (19997#16).getLsbD 4 = true from rfl),
    (show (19997#16).getLsbD 5 = false from rfl),
    (show (19997#16).getLsbD 6 = false from rfl),
    (show (19997#16).getLsbD 7 = false from rfl),
    (show (19997#16).getLsbD 8 = false from rfl),
    (show (19997#16).getLsbD 9 = true from rfl),
    (show (19997#16).getLsbD 10 = true from rfl),
    (show (19997#16).getLsbD 11 = true from rfl),
    (show (19997#16).getLsbD 12 = false from rfl),
    (show (19997#16).getLsbD 13 = false from rfl),
    (show (19997#16).getLsbD 14 = true from rfl),
    (show (19997#16).getLsbD 15 = false from rfl),
    (show (31432#16).getLsbD 0 = false from rfl),
    (show (31432#16).getLsbD 1 = false from rfl),
    (show (31432#16).getLsbD 2 = false from rfl),
    (show (31432#16).getLsbD 3 = true from rfl),
    (show (31432#16).getLsbD 4 = false from rfl),
    (show (31432#16).getLsbD 5 = false from rfl),
    (show (31432#16).getLsbD 6 = true from rfl),
    (show (31432#16).getLsbD 7 = true from rfl),
    (show (31432#16).getLsbD 8 = false from rfl),
    (show (31432#16).getLsbD 9 = true from rfl),
    (show (31432#16).getLsbD 10 = false from rfl),
    (show (31432#16).getLsbD 11 = true from rfl),
    (show (31432#16).getLsbD 12 = true from rfl),
    (show (31432#16).getLsbD 13 = true from rfl),
    (show (31432#16).getLsbD 14 = true from rfl),
    (show (31432#16).getLsbD 15 = false from rfl),
    (show (40953#16).getLsbD 0 = true from rfl),
    (show (40953#16).getLsbD 1 = false from rfl),
    (show (40953#16).getLsbD 2 = false from rfl),
    (show (40953#16).getLsbD 3 = true from rfl),
    (show (40953#16).getLsbD 4 = true from rfl),
    (show (40953#16).getLsbD 5 = true from rfl),
    (show (40953#16).getLsbD 6 = true from rfl),
    (show (40953#16).getLsbD 7 = true from rfl),
    (show (40953#16).getLsbD 8 = true from rfl),
    (show (40953#16).getLsbD 9 = true from rfl),
    (show (40953#16).getLsbD 10 = true from rfl),
    (show (40953#16).getLsbD 11 = true from rfl),
    (show (40953#16).getLsbD 12 = true from rfl),
    (show (40953#16).getLsbD 13 = false from rfl),
    (show (40953#16).getLsbD 14 = false from rfl),
    (show (40953#16).getLsbD 15 = true from rfl),
    (show (43820#16).getLsbD 0 = false from rfl),
    (show (43820#16).getLsbD 1 = false from rfl),
    (show (43820#16).getLsbD 2 = true from rfl),
    (show (43820#16).getLsbD 3 = true from rfl),
    (show (43820#16).getLsbD 4 = false from rfl),
    (show (43820#16).getLsbD 5 = true from rfl),
    (show (43820#16).getLsbD 6 = false from rfl),
    (show (43820#16).getLsbD 7 = false from rfl),
    (show (43820#16).getLsbD 8 = true from rfl),
    (show (43820#16).getLsbD 9 = true from rfl),
    (show (43820#16).getLsbD 10 = false from rfl),
    (show (43820#16).getLsbD 11 = true from rfl),
    (show (43820#16).getLsbD 12 = false from rfl),
    (show (43820#16).getLsbD 13 = true from rfl),
    (show (43820#16).getLsbD 14 = false from rfl),
    (show (43820#16).getLsbD 15 = true from rfl),
    (show (53732#16).getLsbD 0 = false from rfl),
    (show (53732#16).getLsbD 1 = false from rfl),
    (show (53732#16).getLsbD 2 = true from rfl),
    (show (53732#16).getLsbD 3 = false from rfl),
    (show (53732#16).getLsbD 4 = false from rfl),
    (show (53732#16).getLsbD 5 = true from rfl),
    (show (53732#16).getLsbD 6 = true from rfl),
    (show (53732#16).getLsbD 7 = true from rfl),
    (show (53732#16).getLsbD 8 = true from rfl),
    (show (53732#16).getLsbD 9 = false from rfl),
    (show (53732#16).getLsbD 10 = false from rfl),
    (show (53732#16).getLsbD 11 = false from rfl),
    (show (53732#16).getLsbD 12 = true from rfl),
    (show (53732#16).getLsbD 13 = false from rfl),
    (show (53732#16).getLsbD 14 = true from rfl),
    (show (53732#16).getLsbD 15 = true from rfl),
    (show (58673#16).getLsbD 0 = true from rfl),
    (show (58673#16).getLsbD 1 = false from rfl),
    (show (58673#16).getLsbD 2 = false from rfl),
    (show (58673#16).getLsbD 3 = false from rfl),
    (show (58673#16).getLsbD 4 = true from rfl),
    (show (58673#16).getLsbD 5 = true from rfl),
    (show (58673#16).getLsbD 6 = false from rfl),
    (show (58673#16).getLsbD 7 = false from rfl),
    (show (58673#16).getLsbD 8 = true from rfl),
    (show (58673#16).getLsbD 9 = false from rfl),
    (show (58673#16).getLsbD 10 = true from rfl),
    (show (58673#16).getLsbD 11 = false from rfl),
    (show (58673#16).getLsbD 12 = false from rfl),
    (show (58673#16).getLsbD 13 = true from rfl),
    (show (58673#16).getLsbD 14 = true from rfl),
    (show (58673#16).getLsbD 15 = true from rfl),
    Bool.xor_false, Bool.xor_true]
  simp only [hh, Bool.not_true, Bool.not_false]
  have h0 := bit_not (p.getLsbD 0)
  have h1 := bit_not (p.getLsbD 1)
  have h2 := bit_not (p.getLsbD 2)
  have h3 := bit_not (p.getLsbD 3)
  have h4 := bit_not (p.getLsbD 4)
  have h5 := bit_not (p.getLsbD 5)
  have h6 := bit_not (p.getLsbD 6)
  have h7 := bit_not (p.getLsbD 7)
  have h8 := bit_not (p.getLsbD 8)
  have h9 := bit_not (p.getLsbD 9)
  have h10 := bit_not (p.getLsbD 10)
  have h11 := bit_not (p.getLsbD 11)
  have h12 := bit_not (p.getLsbD 12)
  have h13 := bit_not (p.getLsbD 13)
  have h14 := bit_not (p.getLsbD 14)
  have h15 := bit_not (p.getLsbD 15)
  have hs : bit (p.getLsbD 1) = 0 := by rw [hh]; rfl
  have hz : bit false = 0 := rfl
  have ho : bit true = 1 := rfl
  simp only [hz, ho] at *
  omega

theorem edge_upper_check (p : Mask) (hp : p &&& 65533#16 = p) :
    weight (p ^^^ 0#16) ≤ 7 ∨
    weight (p ^^^ 13525#16) ≤ 7 ∨
    weight (p ^^^ 19997#16) ≤ 7 ∨
    weight (p ^^^ 31432#16) ≤ 7 ∨
    weight (p ^^^ 40953#16) ≤ 7 ∨
    weight (p ^^^ 43820#16) ≤ 7 ∨
    weight (p ^^^ 53732#16) ≤ 7 ∨
    weight (p ^^^ 58673#16) ≤ 7 := by
  have hh : p.getLsbD 1 = false := by
    have h := congrArg (fun x : Mask => x.getLsbD 1) hp
    simp only [BitVec.getLsbD_and] at h
    have hm : (65533#16).getLsbD 1 = false := rfl
    rw [hm, Bool.and_false] at h
    exact h.symm
  · have hav := edge_average_0 p hh
    have hm : [weight (p ^^^ 0#16), weight (p ^^^ 13525#16), weight (p ^^^ 19997#16), weight (p ^^^ 31432#16), weight (p ^^^ 40953#16), weight (p ^^^ 43820#16), weight (p ^^^ 53732#16), weight (p ^^^ 58673#16)].sum < 64 := by
      omega
    obtain ⟨w,hw,hwk⟩ := some_le 7 _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl hwk
      | exact Or.inr (Or.inl hwk)
      | exact Or.inr (Or.inr (Or.inl hwk))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hwk)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hwk)))))))

theorem edge_linear (p k : Mask) : edge (p ^^^ k) = edge p ^^^ edge k := by
  simp only [edge, pick_linear]
  ac_rfl


def inside (p : Mask) : Mask :=
  pick p 0 19#16 ^^^
  pick p 1 7#16 ^^^
  pick p 2 78#16 ^^^
  pick p 3 140#16 ^^^
  pick p 4 273#16 ^^^
  pick p 6 1220#16 ^^^
  pick p 7 2248#16 ^^^
  pick p 8 4880#16 ^^^
  pick p 9 9984#16 ^^^
  pick p 10 20032#16 ^^^
  pick p 11 35968#16 ^^^
  pick p 12 12544#16 ^^^
  pick p 13 29184#16 ^^^
  pick p 14 58368#16 ^^^
  pick p 15 51200#16

theorem inside_rule (p : Mask) :
    inside p = pick p 0 (geometricColumn 5 0) ^^^
    pick p 1 (geometricColumn 5 1) ^^^
    pick p 2 (geometricColumn 5 2) ^^^
    pick p 3 (geometricColumn 5 3) ^^^
    pick p 4 (geometricColumn 5 4) ^^^
    pick p 6 (geometricColumn 5 6) ^^^
    pick p 7 (geometricColumn 5 7) ^^^
    pick p 8 (geometricColumn 5 8) ^^^
    pick p 9 (geometricColumn 5 9) ^^^
    pick p 10 (geometricColumn 5 10) ^^^
    pick p 11 (geometricColumn 5 11) ^^^
    pick p 12 (geometricColumn 5 12) ^^^
    pick p 13 (geometricColumn 5 13) ^^^
    pick p 14 (geometricColumn 5 14) ^^^
    pick p 15 (geometricColumn 5 15) := rfl

theorem inside_average_0 (p : Mask) (hh : p.getLsbD 5 = false) :
    ([weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 10123#16), weight (p ^^^ 13525#16), weight (p ^^^ 19997#16), weight (p ^^^ 23875#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16)].sum) = 56 + 8 * bit (p.getLsbD 15) := by
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero, weight, BitVec.getLsbD_xor,
    (show (0#16).getLsbD 0 = false from rfl),
    (show (0#16).getLsbD 1 = false from rfl),
    (show (0#16).getLsbD 2 = false from rfl),
    (show (0#16).getLsbD 3 = false from rfl),
    (show (0#16).getLsbD 4 = false from rfl),
    (show (0#16).getLsbD 5 = false from rfl),
    (show (0#16).getLsbD 6 = false from rfl),
    (show (0#16).getLsbD 7 = false from rfl),
    (show (0#16).getLsbD 8 = false from rfl),
    (show (0#16).getLsbD 9 = false from rfl),
    (show (0#16).getLsbD 10 = false from rfl),
    (show (0#16).getLsbD 11 = false from rfl),
    (show (0#16).getLsbD 12 = false from rfl),
    (show (0#16).getLsbD 13 = false from rfl),
    (show (0#16).getLsbD 14 = false from rfl),
    (show (0#16).getLsbD 15 = false from rfl),
    (show (4958#16).getLsbD 0 = false from rfl),
    (show (4958#16).getLsbD 1 = true from rfl),
    (show (4958#16).getLsbD 2 = true from rfl),
    (show (4958#16).getLsbD 3 = true from rfl),
    (show (4958#16).getLsbD 4 = true from rfl),
    (show (4958#16).getLsbD 5 = false from rfl),
    (show (4958#16).getLsbD 6 = true from rfl),
    (show (4958#16).getLsbD 7 = false from rfl),
    (show (4958#16).getLsbD 8 = true from rfl),
    (show (4958#16).getLsbD 9 = true from rfl),
    (show (4958#16).getLsbD 10 = false from rfl),
    (show (4958#16).getLsbD 11 = false from rfl),
    (show (4958#16).getLsbD 12 = true from rfl),
    (show (4958#16).getLsbD 13 = false from rfl),
    (show (4958#16).getLsbD 14 = false from rfl),
    (show (4958#16).getLsbD 15 = false from rfl),
    (show (10123#16).getLsbD 0 = true from rfl),
    (show (10123#16).getLsbD 1 = true from rfl),
    (show (10123#16).getLsbD 2 = false from rfl),
    (show (10123#16).getLsbD 3 = true from rfl),
    (show (10123#16).getLsbD 4 = false from rfl),
    (show (10123#16).getLsbD 5 = false from rfl),
    (show (10123#16).getLsbD 6 = false from rfl),
    (show (10123#16).getLsbD 7 = true from rfl),
    (show (10123#16).getLsbD 8 = true from rfl),
    (show (10123#16).getLsbD 9 = true from rfl),
    (show (10123#16).getLsbD 10 = true from rfl),
    (show (10123#16).getLsbD 11 = false from rfl),
    (show (10123#16).getLsbD 12 = false from rfl),
    (show (10123#16).getLsbD 13 = true from rfl),
    (show (10123#16).getLsbD 14 = false from rfl),
    (show (10123#16).getLsbD 15 = false from rfl),
    (show (13525#16).getLsbD 0 = true from rfl),
    (show (13525#16).getLsbD 1 = false from rfl),
    (show (13525#16).getLsbD 2 = true from rfl),
    (show (13525#16).getLsbD 3 = false from rfl),
    (show (13525#16).getLsbD 4 = true from rfl),
    (show (13525#16).getLsbD 5 = false from rfl),
    (show (13525#16).getLsbD 6 = true from rfl),
    (show (13525#16).getLsbD 7 = true from rfl),
    (show (13525#16).getLsbD 8 = false from rfl),
    (show (13525#16).getLsbD 9 = false from rfl),
    (show (13525#16).getLsbD 10 = true from rfl),
    (show (13525#16).getLsbD 11 = false from rfl),
    (show (13525#16).getLsbD 12 = true from rfl),
    (show (13525#16).getLsbD 13 = true from rfl),
    (show (13525#16).getLsbD 14 = false from rfl),
    (show (13525#16).getLsbD 15 = false from rfl),
    (show (19997#16).getLsbD 0 = true from rfl),
    (show (19997#16).getLsbD 1 = false from rfl),
    (show (19997#16).getLsbD 2 = true from rfl),
    (show (19997#16).getLsbD 3 = true from rfl),
    (show (19997#16).getLsbD 4 = true from rfl),
    (show (19997#16).getLsbD 5 = false from rfl),
    (show (19997#16).getLsbD 6 = false from rfl),
    (show (19997#16).getLsbD 7 = false from rfl),
    (show (19997#16).getLsbD 8 = false from rfl),
    (show (19997#16).getLsbD 9 = true from rfl),
    (show (19997#16).getLsbD 10 = true from rfl),
    (show (19997#16).getLsbD 11 = true from rfl),
    (show (19997#16).getLsbD 12 = false from rfl),
    (show (19997#16).getLsbD 13 = false from rfl),
    (show (19997#16).getLsbD 14 = true from rfl),
    (show (19997#16).getLsbD 15 = false from rfl),
    (show (23875#16).getLsbD 0 = true from rfl),
    (show (23875#16).getLsbD 1 = true from rfl),
    (show (23875#16).getLsbD 2 = false from rfl),
    (show (23875#16).getLsbD 3 = false from rfl),
    (show (23875#16).getLsbD 4 = false from rfl),
    (show (23875#16).getLsbD 5 = false from rfl),
    (show (23875#16).getLsbD 6 = true from rfl),
    (show (23875#16).getLsbD 7 = false from rfl),
    (show (23875#16).getLsbD 8 = true from rfl),
    (show (23875#16).getLsbD 9 = false from rfl),
    (show (23875#16).getLsbD 10 = true from rfl),
    (show (23875#16).getLsbD 11 = true from rfl),
    (show (23875#16).getLsbD 12 = true from rfl),
    (show (23875#16).getLsbD 13 = false from rfl),
    (show (23875#16).getLsbD 14 = true from rfl),
    (show (23875#16).getLsbD 15 = false from rfl),
    (show (27030#16).getLsbD 0 = false from rfl),
    (show (27030#16).getLsbD 1 = true from rfl),
    (show (27030#16).getLsbD 2 = true from rfl),
    (show (27030#16).getLsbD 3 = false from rfl),
    (show (27030#16).getLsbD 4 = true from rfl),
    (show (27030#16).getLsbD 5 = false from rfl),
    (show (27030#16).getLsbD 6 = false from rfl),
    (show (27030#16).getLsbD 7 = true from rfl),
    (show (27030#16).getLsbD 8 = true from rfl),
    (show (27030#16).getLsbD 9 = false from rfl),
    (show (27030#16).getLsbD 10 = false from rfl),
    (show (27030#16).getLsbD 11 = true from rfl),
    (show (27030#16).getLsbD 12 = false from rfl),
    (show (27030#16).getLsbD 13 = true from rfl),
    (show (27030#16).getLsbD 14 = true from rfl),
    (show (27030#16).getLsbD 15 = false from rfl),
    (show (31432#16).getLsbD 0 = false from rfl),
    (show (31432#16).getLsbD 1 = false from rfl),
    (show (31432#16).getLsbD 2 = false from rfl),
    (show (31432#16).getLsbD 3 = true from rfl),
    (show (31432#16).getLsbD 4 = false from rfl),
    (show (31432#16).getLsbD 5 = false from rfl),
    (show (31432#16).getLsbD 6 = true from rfl),
    (show (31432#16).getLsbD 7 = true from rfl),
    (show (31432#16).getLsbD 8 = false from rfl),
    (show (31432#16).getLsbD 9 = true from rfl),
    (show (31432#16).getLsbD 10 = false from rfl),
    (show (31432#16).getLsbD 11 = true from rfl),
    (show (31432#16).getLsbD 12 = true from rfl),
    (show (31432#16).getLsbD 13 = true from rfl),
    (show (31432#16).getLsbD 14 = true from rfl),
    (show (31432#16).getLsbD 15 = false from rfl),
    Bool.xor_false, Bool.xor_true]
  simp only [hh, Bool.not_true, Bool.not_false]
  have h0 := bit_not (p.getLsbD 0)
  have h1 := bit_not (p.getLsbD 1)
  have h2 := bit_not (p.getLsbD 2)
  have h3 := bit_not (p.getLsbD 3)
  have h4 := bit_not (p.getLsbD 4)
  have h5 := bit_not (p.getLsbD 5)
  have h6 := bit_not (p.getLsbD 6)
  have h7 := bit_not (p.getLsbD 7)
  have h8 := bit_not (p.getLsbD 8)
  have h9 := bit_not (p.getLsbD 9)
  have h10 := bit_not (p.getLsbD 10)
  have h11 := bit_not (p.getLsbD 11)
  have h12 := bit_not (p.getLsbD 12)
  have h13 := bit_not (p.getLsbD 13)
  have h14 := bit_not (p.getLsbD 14)
  have h15 := bit_not (p.getLsbD 15)
  have hs : bit (p.getLsbD 5) = 0 := by rw [hh]; rfl
  have hz : bit false = 0 := rfl
  have ho : bit true = 1 := rfl
  simp only [hz, ho] at *
  omega

theorem inside_upper_check (p : Mask) (hp : p &&& 65503#16 = p) :
    weight (p ^^^ 0#16) ≤ 8 ∨
    weight (p ^^^ 4958#16) ≤ 8 ∨
    weight (p ^^^ 10123#16) ≤ 8 ∨
    weight (p ^^^ 13525#16) ≤ 8 ∨
    weight (p ^^^ 19997#16) ≤ 8 ∨
    weight (p ^^^ 23875#16) ≤ 8 ∨
    weight (p ^^^ 27030#16) ≤ 8 ∨
    weight (p ^^^ 31432#16) ≤ 8 := by
  have hh : p.getLsbD 5 = false := by
    have h := congrArg (fun x : Mask => x.getLsbD 5) hp
    simp only [BitVec.getLsbD_and] at h
    have hm : (65503#16).getLsbD 5 = false := rfl
    rw [hm, Bool.and_false] at h
    exact h.symm
  · have hav := inside_average_0 p hh
    have hm : [weight (p ^^^ 0#16), weight (p ^^^ 4958#16), weight (p ^^^ 10123#16), weight (p ^^^ 13525#16), weight (p ^^^ 19997#16), weight (p ^^^ 23875#16), weight (p ^^^ 27030#16), weight (p ^^^ 31432#16)].sum < 72 := by
      have hb : bit (p.getLsbD 15) ≤ 1 := by unfold bit; split <;> decide
      omega
    obtain ⟨w,hw,hwk⟩ := some_le 8 _ hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Or.inl hwk
      | exact Or.inr (Or.inl hwk)
      | exact Or.inr (Or.inr (Or.inl hwk))
      | exact Or.inr (Or.inr (Or.inr (Or.inl hwk)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hwk))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hwk)))))))

theorem inside_linear (p k : Mask) : inside (p ^^^ k) = inside p ^^^ inside k := by
  simp only [inside, pick_linear]
  ac_rfl


theorem full_structural_upper (p : Mask) (hp : p &&& 65535#16 = p) :
    ∃ q : Mask, q &&& 65535#16 = q ∧ full q = full p ∧ weight q ≤ 7 := by
  have bound := full_upper_check p hp
  rcases bound with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15
  · refine ⟨p ^^^ 0#16, masked_xor hp (by decide), ?_, h0⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 4958#16, masked_xor hp (by decide), ?_, h1⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 10123#16, masked_xor hp (by decide), ?_, h2⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 13525#16, masked_xor hp (by decide), ?_, h3⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 19997#16, masked_xor hp (by decide), ?_, h4⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 23875#16, masked_xor hp (by decide), ?_, h5⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 27030#16, masked_xor hp (by decide), ?_, h6⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 31432#16, masked_xor hp (by decide), ?_, h7⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 36007#16, masked_xor hp (by decide), ?_, h8⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 40953#16, masked_xor hp (by decide), ?_, h9⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 43820#16, masked_xor hp (by decide), ?_, h10⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 47218#16, masked_xor hp (by decide), ?_, h11⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 49850#16, masked_xor hp (by decide), ?_, h12⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 53732#16, masked_xor hp (by decide), ?_, h13⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 58673#16, masked_xor hp (by decide), ?_, h14⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp
  · refine ⟨p ^^^ 63087#16, masked_xor hp (by decide), ?_, h15⟩
    rw [full_linear]
    change full p ^^^ 0#16 = full p
    simp

#print axioms full_structural_upper

theorem corner_structural_upper (p : Mask) (hp : p &&& 65534#16 = p) :
    ∃ q : Mask, q &&& 65534#16 = q ∧ corner q = corner p ∧ weight q ≤ 8 := by
  have bound := corner_upper_check p hp
  rcases bound with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · refine ⟨p ^^^ 0#16, masked_xor hp (by decide), ?_, h0⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 4958#16, masked_xor hp (by decide), ?_, h1⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 27030#16, masked_xor hp (by decide), ?_, h2⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 31432#16, masked_xor hp (by decide), ?_, h3⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 43820#16, masked_xor hp (by decide), ?_, h4⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 47218#16, masked_xor hp (by decide), ?_, h5⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 49850#16, masked_xor hp (by decide), ?_, h6⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp
  · refine ⟨p ^^^ 53732#16, masked_xor hp (by decide), ?_, h7⟩
    rw [corner_linear]
    change corner p ^^^ 0#16 = corner p
    simp

#print axioms corner_structural_upper

theorem edge_structural_upper (p : Mask) (hp : p &&& 65533#16 = p) :
    ∃ q : Mask, q &&& 65533#16 = q ∧ edge q = edge p ∧ weight q ≤ 7 := by
  have bound := edge_upper_check p hp
  rcases bound with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · refine ⟨p ^^^ 0#16, masked_xor hp (by decide), ?_, h0⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 13525#16, masked_xor hp (by decide), ?_, h1⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 19997#16, masked_xor hp (by decide), ?_, h2⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 31432#16, masked_xor hp (by decide), ?_, h3⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 40953#16, masked_xor hp (by decide), ?_, h4⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 43820#16, masked_xor hp (by decide), ?_, h5⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 53732#16, masked_xor hp (by decide), ?_, h6⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp
  · refine ⟨p ^^^ 58673#16, masked_xor hp (by decide), ?_, h7⟩
    rw [edge_linear]
    change edge p ^^^ 0#16 = edge p
    simp

#print axioms edge_structural_upper

theorem inside_structural_upper (p : Mask) (hp : p &&& 65503#16 = p) :
    ∃ q : Mask, q &&& 65503#16 = q ∧ inside q = inside p ∧ weight q ≤ 8 := by
  have bound := inside_upper_check p hp
  rcases bound with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · refine ⟨p ^^^ 0#16, masked_xor hp (by decide), ?_, h0⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 4958#16, masked_xor hp (by decide), ?_, h1⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 10123#16, masked_xor hp (by decide), ?_, h2⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 13525#16, masked_xor hp (by decide), ?_, h3⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 19997#16, masked_xor hp (by decide), ?_, h4⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 23875#16, masked_xor hp (by decide), ?_, h5⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 27030#16, masked_xor hp (by decide), ?_, h6⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp
  · refine ⟨p ^^^ 31432#16, masked_xor hp (by decide), ?_, h7⟩
    rw [inside_linear]
    change inside p ^^^ 0#16 = inside p
    simp

#print axioms inside_structural_upper

end LightsOutStructure
