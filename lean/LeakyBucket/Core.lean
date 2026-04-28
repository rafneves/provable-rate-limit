namespace LeakyBucket

structure BucketConfiguration where
  capacity : Nat
  leakRate : Nat
  deriving Inhabited

structure BucketState where
  level : Nat
  lastUpdate : Nat
  deriving Inhabited

structure ProcessRequestResult where
  newState  : BucketState
  isAllowed : Bool

def BucketState.levelAfterLeak (config : BucketConfiguration) (now : Nat) (s : BucketState) : Nat :=
  if s.level >= leaked then s.level - leaked else 0
  where
    elapsed := now - s.lastUpdate
    leaked := elapsed * config.leakRate

def processRequest (config : BucketConfiguration) (now : Nat) (s : BucketState) : ProcessRequestResult :=
  if nextLevel < config.capacity then
    { newState := { level := nextLevel + 1, lastUpdate := now },
      isAllowed := true }
  else
    { newState := s,
      isAllowed := false }
  where
    nextLevel := s.levelAfterLeak config now

example : (processRequest { capacity := 10, leakRate := 1 } 1 { level := 10, lastUpdate := 0 }).isAllowed = true := by
  decide

/-! ## levelAfterLeak Properties -/

-- Leaking never increases the bucket level
theorem levelAfterLeak_le_level (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    s.levelAfterLeak c now ≤ s.level := by
  unfold BucketState.levelAfterLeak
  -- Create two branches based on (s.level >= leaked)
  split
  case isTrue h_can_leak =>
    -- Case: levelAfterLeak = s.level - leaked
    -- Subtracting a positive number always reduces the result
    exact Nat.sub_le s.level _
  case isFalse h_drained =>
    -- Case: levelAfterLeak = 0
    -- Zero is less than or equal to any natural number
    exact Nat.zero_le s.level

-- Sufficient elapsed time fully drains the bucket
theorem levelAfterLeak_eq_zero_when_drained (c : BucketConfiguration) (s : BucketState) (now : Nat)
    (hEnoughTimeHasPassed : now ≥ s.lastUpdate + (s.level + 1)) (hLeak : c.leakRate > 0) :
    s.levelAfterLeak c now = 0 := by

  -- Identify the units that would leak over the elapsed time.
  let elapsed := now - s.lastUpdate
  let leaked  := elapsed * c.leakRate

  -- Prove that the leak capacity strictly exceeds the current bucket level.
  have h_bound : s.level < leaked :=
    -- Re-orient and commute terms to match the Lean's subtraction theorem requirements.
    let h_commuted : (s.level + 1) + s.lastUpdate ≤ now := by
      rw [Nat.add_comm];
      exact hEnoughTimeHasPassed

    calc s.level
      -- By definition, any number is strictly less than its successor.
      _ < s.level + 1          := Nat.lt_succ_self s.level
      -- The time elapsed is at least the bucket level plus one.
      _ ≤ elapsed              := Nat.le_sub_of_add_le h_commuted
      -- Explicitly multiply by one so we can relate with leak rate afterward.
      _ = elapsed * 1          := (Nat.mul_one elapsed).symm
      -- Since leakRate ≥ 1, the total leak exceeds the elapsed time.
      _ ≤ elapsed * c.leakRate := Nat.mul_le_mul_left elapsed hLeak

  -- Expand the function and align the internal terms with our 'leaked' variable.
  unfold BucketState.levelAfterLeak

  -- Tell lean to figure out that using the names we defined into the current goal
  -- is the same as the following expression.
  show (if s.level ≥ leaked then s.level - leaked else 0) = 0

  -- Since we established (s.level < leaked), the 'if' condition is False.
  -- We resolve the function to its 'else' branch (0) directly.
  rw [if_neg (Nat.not_le_of_gt h_bound)]


/-! ## Safety Properties -/

-- A request is allowed iff the leaked level is below capacity
theorem processRequest_isAllowed_iff (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    (processRequest c now s).isAllowed = true ↔ s.levelAfterLeak c now < c.capacity := by
  unfold processRequest
  simp only [processRequest.nextLevel]
  split
  case isTrue hWithinCapacity =>
    -- Case: levelAfterLeak + 1 ≤ capacity
    -- Given that we are within capacity after the leak, we are sure that prior level
    -- was below the capacity
    simp only [hWithinCapacity]

  case isFalse hCapacityExceeded =>
    show false ↔ s.levelAfterLeak c now < c.capacity
    rw [iff_false_intro hCapacityExceeded]
    simp

theorem processRequest_allowed_iff_state_1 (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    (processRequest c now s).isAllowed = true ↔
    (processRequest c now s).newState = { level := s.levelAfterLeak c now + 1, lastUpdate := now } := by
  -- Expand the processRequest logic to access the internal branching logic.
  unfold processRequest
  simp only [processRequest.nextLevel]

  -- Branching Analysis
  split
  case isTrue hAllowed =>
    -- Case: Allowed (nextLevel < capacity)
    -- The request fits. Thus the boolean flag and the updated record match perfectly.
    simp only [hAllowed]
  case isFalse hDenied =>
    -- Case: Denied (nextLevel ≥ capacity)
    -- We prove by contradiction that when an request is denied the state cannot update.
    simp only [Bool.false_eq_true, false_iff]
    intro h_impossible_update


    -- Decompose the current state ('s') into its fields to allow the injection tactic to compare
    -- the previous state directly with the hypothetical new state.
    cases s with | mk level lastUpdate =>
      injection h_impossible_update with h_level h_time

      have h_level_simplified : level + 1 = level := by
              -- Expand the internal leak logic (level - (elapsed * rate)).
              unfold BucketState.levelAfterLeak at h_level
              unfold BucketState.levelAfterLeak.leaked BucketState.levelAfterLeak.elapsed at h_level

              -- Since the timestamps match (now = lastUpdate), time elapsed is zero.
              rw [h_time] at h_level
              rw [Nat.sub_self] at h_level

              -- With zero time elapsed, the leak is zero.
              -- This reduces the state update equation to: level = level + 1.
              rw [Nat.zero_mul] at h_level

              -- h_level is 'level = level + 1', so we flip it to get 'level + 1 = level'
              exact Eq.symm h_level

      -- Conclusion:
      --   · In programming terms: it is impossible for n == n + 1.
      --   · In Lean terms: a number cannot be equal to its own successor.
      -- This proves the "Updated State" on a "Denied Request" is a logical impossibility.
      exact Nat.succ_ne_self level h_level_simplified

theorem processRequest_preserves_capacity_1 (c : BucketConfiguration) (now : Nat) (s : BucketState)
    (hLevelValid : s.level ≤ c.capacity) :
    (processRequest c now s).newState.level ≤ c.capacity := by
  unfold processRequest

  -- We analyze the decision guard: (nextLevel ≤ capacity)
  split
  case isTrue hWithinCapacity =>
    -- Case: nextLevel < capacity
    -- It is safe to allow just one more request
    exact Nat.succ_le_of_lt hWithinCapacity

  case isFalse hCapacityExceeded =>
    -- Case: nextLevel >= capacity
    -- The state remains unchanged. As we started with a valid level
    -- we are sure we will continue consistent
    exact hLevelValid

/-! ## Well-Configuredness -/

-- A configuration is a real rate limiter (not a kill switch).
-- capacity = 0 or leakRate = 0 are valid operator choices to immediately deny all
-- requests, but liveness only holds when neither degenerate mode is active.
def WellConfigured (c : BucketConfiguration) : Prop :=
  c.capacity > 0 ∧ c.leakRate > 0

/-! ## Liveness Properties -/

-- Given a well configured instance and enough elapsed time, requests are always eventually allowed
theorem request_allowed_when_elapsed_sufficient (c : BucketConfiguration) (s : BucketState) (now : Nat)
    (hWC : WellConfigured c) (hEnoughTimeHasPassed : now ≥ s.lastUpdate + s.level + 1) :
    (processRequest c now s).isAllowed = true := by
  -- Use our previous result: a request is allowed if levelAfterLeak < capacity
  rw [processRequest_isAllowed_iff]

  -- Show that because enough time has passed, the bucket has fully drained
  have hEmpty : s.levelAfterLeak c now = 0 := by
    apply levelAfterLeak_eq_zero_when_drained
    · exact hEnoughTimeHasPassed
    · exact hWC.right -- leakRate > 0

  -- Replace '0' into our gatekeeper condition.
  -- The condition 'levelAfterLeak < capacity' becomes '0 < capacity'.
  rw [hEmpty]

  -- Since hWC (WellConfigured) guarantees capacity > 0,
  -- the "less than" check is trivially satisfied.
  show 0 < c.capacity
  exact hWC.left
