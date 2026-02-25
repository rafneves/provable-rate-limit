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
  unfold BucketState.levelAfterLeak; split <;> omega

-- Sufficient elapsed time fully drains the bucket
theorem levelAfterLeak_eq_zero_when_drained (c : BucketConfiguration) (s : BucketState) (now : Nat)
    (hEnoughTime : now ≥ s.lastUpdate + s.level + 1) (hLeak : c.leakRate > 0) :
    s.levelAfterLeak c now = 0 := by
  unfold BucketState.levelAfterLeak
  simp only [BucketState.levelAfterLeak.elapsed, BucketState.levelAfterLeak.leaked]
  -- elapsed ≥ level+1, so elapsed * leakRate ≥ (level+1) * leakRate ≥ level+1 > level
  have elapsedGe : now - s.lastUpdate ≥ s.level + 1 := by omega
  have := Nat.mul_le_mul_right c.leakRate elapsedGe
  have := Nat.le_mul_of_pos_right (s.level + 1) hLeak
  split <;> omega

/-! ## Safety Properties -/

-- A request is allowed iff the leaked level is below capacity
theorem processRequest_isAllowed_iff (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    (processRequest c now s).isAllowed = true ↔ s.levelAfterLeak c now < c.capacity := by
  unfold processRequest; simp only [processRequest.nextLevel]; split <;> simp_all

-- Allowed ↔ state updates to {levelAfterLeak + 1, now}; rejected ↔ state unchanged
theorem processRequest_allowed_iff_state (c : BucketConfiguration) (now : Nat) (s : BucketState) :
    (processRequest c now s).isAllowed = true ↔
    (processRequest c now s).newState = { level := s.levelAfterLeak c now + 1, lastUpdate := now } := by
  unfold processRequest; simp only [processRequest.nextLevel]; split <;> simp_all
  -- Contradiction: newState = s implies lastUpdate = now, so elapsed = 0,
  -- so levelAfterLeak = level, but then level + 1 = level
  intro h
  obtain ⟨hlev, htime⟩ := BucketState.mk.inj h.symm
  unfold BucketState.levelAfterLeak at hlev
  simp only [BucketState.levelAfterLeak.elapsed, BucketState.levelAfterLeak.leaked, htime, Nat.sub_self] at hlev
  simp at hlev

-- The bucket level never exceeds capacity
theorem processRequest_preserves_capacity (c : BucketConfiguration) (now : Nat) (s : BucketState)
    (hBounded : s.level ≤ c.capacity) :
    (processRequest c now s).newState.level ≤ c.capacity := by
  have := levelAfterLeak_le_level c now s
  unfold processRequest; simp only [processRequest.nextLevel]; split <;> simp <;> omega

/-! ## Well-Configuredness -/

-- A configuration is a real rate limiter (not a kill switch).
-- capacity = 0 or leakRate = 0 are valid operator choices to immediately deny all
-- requests, but liveness only holds when neither degenerate mode is active.
def WellConfigured (c : BucketConfiguration) : Prop :=
  c.capacity > 0 ∧ c.leakRate > 0

/-! ## Liveness Properties -/

-- Given a well configured instance and enough elapsed time, requests are always eventually allowed
theorem request_allowed_when_elapsed_sufficient (c : BucketConfiguration) (s : BucketState) (now : Nat)
    (hWC : WellConfigured c) (hEnoughTime : now ≥ s.lastUpdate + s.level + 1) :
    (processRequest c now s).isAllowed = true := by
  rw [processRequest_isAllowed_iff, levelAfterLeak_eq_zero_when_drained c s now hEnoughTime hWC.right]
  exact hWC.left
