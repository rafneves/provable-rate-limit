import Lean.Util.Reprove
import LeakyBucket.Thm.Request
import LeakyBucket.Thm.RateLimit

/-! # How short can the proofs be?

The same theorems as in `Request.lean` and `RateLimit.lean`, but here Lean's tactics do most of
the work.

The key idea is to use:

- `reprove`: a command that proves an existing theorem again, without repeating its statement. The new
  proof has no name, so when a proof uses another theorem, it is the original one.
- `grind`: a tactic that receives the definitions and theorems it may use, and looks for the proof by itself.
-/

namespace LeakyBucket

/-! ## One request -/

reprove levelAfterLeak_le_level by
  grind [BucketState.levelAfterLeak]

-- `grind` is weak at multiplying two variables, so we give it that step
reprove levelAfterLeak_eq_zero_when_drained by
  intro c s now _ hLeak
  have hElapsedLeLeaked := Nat.mul_le_mul_left (now - s.lastUpdate) hLeak
  grind [BucketState.levelAfterLeak, BucketState.levelAfterLeak.leaked, BucketState.levelAfterLeak.elapsed]

reprove processRequest_isAllowed_iff by
  grind [processRequest, processRequest.nextLevel]

reprove processRequest_allowed_iff_state by
  grind [processRequest, processRequest.nextLevel, BucketState.levelAfterLeak,
    BucketState.levelAfterLeak.leaked, BucketState.levelAfterLeak.elapsed]

reprove processRequest_preserves_capacity by
  grind [processRequest, processRequest.nextLevel]

reprove request_allowed_when_elapsed_sufficient by
  grind [WellConfigured, processRequest_isAllowed_iff, levelAfterLeak_eq_zero_when_drained]

/-! ## Many requests -/

reprove countAllowed_cons_allowed by
  grind [countAllowed, processRequest, processRequest.nextLevel]

reprove countAllowed_cons_denied by
  grind [countAllowed, processRequest, processRequest.nextLevel]

reprove level_le_levelAfterLeak_add_leaked by
  grind [BucketState.levelAfterLeak, BucketState.levelAfterLeak.leaked, BucketState.levelAfterLeak.elapsed]

-- Tactics don't choose the induction for us, and we still have to point to the key facts
reprove countAllowed_add_level_le by
  intro c s stop requests hLevelValid hBeforeStop
  induction requests generalizing s with
  | nil => grind [countAllowed]
  | cons now later ih =>
    have hElapsed : stop - s.lastUpdate = (stop - max now s.lastUpdate) + (now - s.lastUpdate) := by
      grind [List.mem_cons_self]
    have hLeak := level_le_levelAfterLeak_add_leaked c now s
    grind [countAllowed_cons_allowed, countAllowed_cons_denied, Nat.add_mul]

reprove countAllowed_le_capacity_add_leak by
  intro c s start stop requests hInWindow
  induction requests with
  | nil => grind [countAllowed]
  | cons now later ih =>
    have hNow := hInWindow now List.mem_cons_self
    have hShorter : (stop - max now s.lastUpdate) * c.leakRate ≤ (stop - start) * c.leakRate :=
      Nat.mul_le_mul_right c.leakRate (by omega)
    have hLater := countAllowed_add_level_le c
      { level := s.levelAfterLeak c now + 1, lastUpdate := max now s.lastUpdate } stop later
    grind [countAllowed_cons_allowed, countAllowed_cons_denied]

end LeakyBucket
