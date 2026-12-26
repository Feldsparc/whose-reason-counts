import Std

/- Selected proof obligations. Grades can be represented by ranks.
   The paper supplies the reduction from reports to these counts. -/
namespace Audit

inductive Grade where
  | no | openQuestion | yes
  deriving DecidableEq, Repr
open Grade

structure Record where
  accepted : Bool
  parties : Grade
  judge : Grade
  incorporates : Bool

def cardA : Record := ⟨true, no, yes, false⟩
def cardB : Record := ⟨true, yes, no, false⟩
def cardC : Record := ⟨true, yes, yes, false⟩
def cardD : Record := ⟨true, yes, yes, true⟩

def adopts (r : Record) : Prop :=
  r.accepted = true ∧ r.parties = yes ∧ r.judge = yes ∧ r.incorporates = true

theorem disposition_ambiguous :
    cardA.accepted = cardB.accepted ∧ cardA.judge ≠ cardB.judge ∧
    cardA.parties ≠ cardB.parties := by decide

theorem cannot_infer : ¬ (∀ r : Record, r.accepted = true → r.parties = yes →
    r.judge = yes) := by
  intro h
  have bad := h cardB rfl rfl
  cases bad

theorem adoption_needs_link :
    ∃ a b : Record, a.accepted = b.accepted ∧ a.parties = b.parties ∧
    a.judge = b.judge ∧ adopts a ∧ ¬ adopts b := by
  refine ⟨cardD, cardC, rfl, rfl, rfl, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro h
    cases h.2.2.2

def bridge (r : Record) : Prop :=
  r.accepted = true → r.parties = yes → r.judge = yes ∧ r.incorporates = true

theorem premise_exact (allowed : Record → Prop) :
    (∀ r, allowed r → r.accepted = true → r.parties = yes → adopts r) ↔
    (∀ r, allowed r → bridge r) := by
  constructor
  · intro h r hr ha hp
    exact (h r hr ha hp).2.2
  · intro h r hr ha hp
    exact ⟨ha, hp, h r hr ha hp⟩

theorem via_clause (r : Record) (accepted : r.accepted = true)
    (rule : r.parties = yes → r.incorporates = true → r.judge = yes) :
    adopts r ↔ r.parties = yes ∧ r.incorporates = true := by
  constructor
  · exact fun h => ⟨h.2.1, h.2.2.2⟩
  · exact fun h => ⟨accepted, h.1, rule h.1 h.2, h.2⟩

theorem self_contained (r : Record) (accepted : r.accepted = true)
    (rule : r.incorporates = true → r.parties = yes ∧ r.judge = yes) :
    adopts r ↔ r.incorporates = true := by
  constructor
  · exact fun h => h.2.2.2
  · exact fun h => ⟨accepted, (rule h).1, (rule h).2, h⟩

abbrev Candidate := Bool × Bool × Bool
def passages : List Candidate := [(true,true,false), (true,false,true), (false,true,true)]
def pairs (xs : List Candidate) : Candidate :=
  (xs.any (fun a => a.1 && a.2.1), xs.any (fun a => a.1 && a.2.2),
   xs.any (fun a => a.2.1 && a.2.2))
def completeReason (xs : List Candidate) :=
  xs.any (fun a => a.1 && a.2.1 && a.2.2)

theorem unrelated_passages :
    pairs passages = (true,true,true) ∧
    pairs passages = pairs ((true,true,true) :: passages) ∧
    completeReason passages ≠ completeReason ((true,true,true) :: passages) := by decide

def code (complete found : Bool) : Grade :=
  if found then yes else if complete then no else openQuestion

theorem missing_ne_silent : code false false ≠ code true false := by decide

def unit (p : Prop) [Decidable p] : Nat := if p then 1 else 0
def deficit (t h : Nat) : Nat := t + 1 - h

-- u counts inflated witnesses, s all current understatements.
theorem start {t h u s bad : Nat}
    (witnesses : t + 1 ≤ h + u) (disjoint : u + s ≤ bad) :
    deficit t h + s ≤ bad := by
  unfold deficit
  omega

-- If every one of the w witnesses exceeded m, each would be faulty.
theorem live_lower {w bad t L m : Nat} (enough : t < w) (budget : bad ≤ t)
    (allHigh : m < L → w ≤ bad) : L ≤ m := by
  apply Nat.le_of_not_lt
  intro h
  have := allHigh h
  omega

theorem history_upper {t U m below : Nat} (few : below ≤ t)
    (rank : U < m → t + 1 ≤ below) : m ≤ U := by
  apply Nat.le_of_not_lt
  intro h
  have := rank h
  omega

theorem batch_witnesses {t e w lost wrong kept : Nat} (cover : 2*t+e+1 ≤ w)
    (loss : lost ≤ e) (fault : wrong ≤ t) (account : w ≤ kept+lost+wrong) :
    t+1 ≤ kept := by omega

theorem split_batch {k t e : Nat} (small : k ≤ 2*t+e) :
    ∃ a b c : Nat, a ≤ e ∧ b ≤ t ∧ c ≤ t ∧ a+b+c=k := by
  exact ⟨min k e, min (k-e) t, k-e-t, by omega, by omega, by omega, by omega⟩

-- x is the selected minimum. p is its panel's true grade. y is a new report.
-- s counts understatements at the other slots. h counts old reports ≤ m.
theorem renewal {t m p x y h s : Nat} (bounds : x ≤ m ∧ m ≤ p)
    (pending : x = m → h ≤ t) :
    1 + (deficit t (h + unit (y ≤ m)) + (s + unit (y < p))) ≤
    deficit t h + (s + unit (x < p)) + unit (y ≠ p) := by
  unfold deficit unit
  by_cases eq : x = m
  · have := pending eq
    repeat' first | omega | split
  · repeat' first | omega | split

-- An inductive run composes renewals with retries that leave potential fixed.
inductive Run : Nat → Nat → Nat → Nat → Nat → Prop where
  | done (v : Nat) : Run v v 0 0 0
  | retry {v w n a e} : Run v w n a e → Run v w (n+1) a (e+1)
  | step {v u w n a b e} : 1+u ≤ v+b → Run u w n a e → Run v w (n+1) (a+b) e

theorem accounting {v w n a e : Nat} (r : Run v w n a e) :
    n + w ≤ v + a + e := by
  induction r with
  | done => omega
  | retry _ ih => omega
  | step h _ ih => omega

theorem shared_bound {v w n a e initial t cap : Nat}
    (r : Run v w n a e) (startBound : v ≤ initial)
    (cost : initial+a ≤ t) (erasures : e ≤ cap) : n ≤ t+cap := by
  have := accounting r
  omega

-- Count directly on lists of (true panel value, received report).
abbrev Reports := List (Nat × Nat)
def count (f : Nat → Nat → Nat) : Reports → Nat
  | [] => 0
  | (p,x) :: rs => f p x + count f rs

def faults := count (fun p x => unit (x ≠ p))
def witnesses (m : Nat) := count (fun p _ => unit (p = m))
def weak (m : Nat) := count (fun _ x => unit (x ≤ m))
def strict (m : Nat) := count (fun _ x => unit (x < m))
def under := count (fun p x => unit (x < p))

theorem direct_initial (rs : Reports) (m : Nat) :
    witnesses m rs + under rs ≤ weak m rs + faults rs ∧
    under rs ≤ faults rs := by
  unfold witnesses under weak faults
  induction rs with
  | nil => simp [count]
  | cons a rs ih =>
    rcases a with ⟨p,x⟩
    simp only [count, unit] at *
    repeat' first | omega | split

theorem potential_bound (rs : Reports) (t m : Nat)
    (cover : t+1 ≤ witnesses m rs) :
    deficit t (weak m rs) + under rs ≤ faults rs := by
  have := direct_initial rs m
  unfold deficit
  omega

theorem current_certificate (rs : Reports) (t m : Nat)
    (cover : t+1 ≤ witnesses m rs) (budget : faults rs ≤ t) :
    1 ≤ weak m rs := by
  have := direct_initial rs m
  omega

theorem count_low (rs : Reports) (m : Nat)
    (minimum : ∀ a ∈ rs, m ≤ a.1) : strict m rs ≤ faults rs := by
  unfold strict faults
  induction rs with
  | nil => simp [count]
  | cons a rs ih =>
    rcases a with ⟨p,x⟩
    have hp : m ≤ p := minimum (p,x) (by simp)
    have h := ih (fun a ha => minimum a (List.mem_cons_of_mem _ ha))
    simp only [count, unit] at *
    repeat' first | omega | split

theorem two_lows (rs : Reports) (top : ∀ a ∈ rs, 1 ≤ a.1)
    (twice : 2 ≤ strict 1 rs) : 1 < faults rs := by
  have := count_low rs 1 top
  omega

-- With k pooled calls and no request of the failed field, there are
-- k−t pooled contradictions. With its singleton add exactly one.
theorem scarce {k t : Nat} (stock : k ≤ 2*t) :
    k - t ≤ t ∧ (k < 2*t → k - t + 1 ≤ t) := by omega


-- Strict descent INCLUDING unused fault and erasure allowances.
-- v and w denote Φ before and after the next attempt, b counts its fault.
def fuel (v faultsLeft lossesLeft : Nat) : Nat := v + faultsLeft + lossesLeft

theorem valid_step {v w b f e : Nat} (enough : b ≤ f)
    (renew : 1+w ≤ v+b) : fuel w (f-b) e < fuel v f e := by
  unfold fuel
  omega

theorem valid_loss (v f e : Nat) : fuel v f e < fuel v f (e+1) := by
  unfold fuel
  omega

theorem no_infinite_run (r : Nat → Nat) (drops : ∀ i, r (i+1) < r i) : False := by
  have bound (i : Nat) : i + r i ≤ r 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := drops i
      omega
  have := bound (r 0+1)
  omega


-- For any finite prefix after the cover has been filled.
-- extra counts *all* attempts thereafter, including lost renewals.
theorem workload {cover initBad initLost extra laterBad laterLost v w t e : Nat}
    (initial : v ≤ initBad)
    (trace : Run v w extra laterBad laterLost)
    (badBudget : initBad + laterBad ≤ t)
    (lostBudget : initLost + laterLost ≤ e) :
    cover + initLost + extra ≤ cover + t + e ∧
    extra - laterLost ≤ initBad + laterBad := by
  have := accounting trace
  omega

theorem no_five_renewals {initBad v w laterBad : Nat}
    (initial : v ≤ initBad)
    (budget : initBad + laterBad ≤ 1)
    (trace : Run v w 5 laterBad 0) : False := by
  have := accounting trace
  omega


/-- Arbitrary pairs and an attaining pair have different quantifiers.
    d is the minimum coverage. sep compares reports, target is the required output. -/
theorem exact_distance {World Out : Type} (target : World → Out)
    (sep : World → World → Nat) (d : Nat)
    (arbitrary : ∀ a b, target a ≠ target b → d ≤ sep a b)
    (attains : ∃ a b, target a ≠ target b ∧ sep a b = d)
    (limit : Nat) :
    (∀ a b, target a ≠ target b → limit < sep a b) ↔ limit < d := by
  constructor
  · intro allPairs
    obtain ⟨a,b,diff,equal⟩ := attains
    rw [← equal]
    exact allPairs a b diff
  · intro h a b diff
    exact Nat.lt_of_lt_of_le h (arbitrary a b diff)

/-- Count how many panels differ on two arbitrary records.
    A hit on a minimal minimizer forces a different report. -/
def hits := count (fun hit _ => unit (hit = 1))
def differences := count (fun _ diff => unit (diff = 1))

theorem incidence (rs : Reports)
    (changes : ∀ a ∈ rs, a.1 = 1 → a.2 = 1) :
    hits rs ≤ differences rs := by
  unfold hits differences
  induction rs with
  | nil => simp [count]
  | cons a rs ih =>
    rcases a with ⟨i,j⟩
    have step : i = 1 → j = 1 := changes (i,j) (by simp)
    have tail := ih (fun r hr => changes r (List.mem_cons_of_mem _ hr))
    simp only [count, unit] at *
    repeat' first | omega | split

theorem hit_distinguishes {ma mb valueA valueB : Nat} (lower : ma < mb)
    (hit : valueA = ma) (other : mb ≤ valueB) : valueA ≠ valueB := by omega

end Audit
