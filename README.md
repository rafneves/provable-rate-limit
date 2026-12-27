# Provable Rate Limiter

A formally verified rate limiter in Lean 4, with a working FFI bridge to Go. The goal is not a production rate limiter — it is to answer a concrete question: **what can be formally guaranteed, and where does the guarantee stop?**

## Algorithm

The continuous-state leaky bucket (GCRA) as specified in ITU-T I.371 [Annex A]: a bucket of fixed capacity drains continuously at a fixed rate; each admitted request adds one unit to the level; a request is denied when the bucket is full. The same algorithm governs API rate limiting at Shopify and others.

## What Is Proved

`LeakyBucket/Core.lean` contains only the algorithm, and the theorems about it are in `LeakyBucket/Thm`. The key properties:

- **Safety** ([`Thm/Request.lean`](lean/LeakyBucket/Thm/Request.lean)): if the bucket level starts within capacity, processing a request keeps it within capacity.
- **Rate limit** ([`Thm/RateLimit.lean`](lean/LeakyBucket/Thm/RateLimit.lean)): in any window of time, at most `capacity + elapsed * leakRate` requests are allowed. Timestamps can arrive in any order inside the window, because the bucket never lets its own time go backwards.
- **Liveness** ([`Thm/Request.lean`](lean/LeakyBucket/Thm/Request.lean)): given a `WellConfigured` instance (capacity > 0, leakRate > 0) and sufficient elapsed time since the last admitted request, the next request is allowed.

`WellConfigured` makes the liveness precondition explicit: with capacity = 0 every request is denied, and with leakRate = 0 the bucket never drains, so requests are denied once it fills up. Both are valid configurations. The theorem holds only when neither degenerate case is active.

These proofs are written step by step, to show why each theorem is true. [`Thm/UsingTactics.lean`](lean/LeakyBucket/Thm/UsingTactics.lean) proves the same theorems again with [`grind`](https://lean-lang.org/doc/reference/latest/The--grind--tactic/), to show how short they can be when Lean finds most of the steps.

## References

[^1]: ITU-T, "Traffic control and congestion control in B-ISDN," Recommendation I.371, International Telecommunication Union, March 2004. <https://www.itu.int/rec/T-REC-I.371-200403-I/en>

[^2]: Shopify, "REST Admin API rate limits." <https://shopify.dev/docs/api/admin-rest/usage/rate-limits>

## License

See [LICENSE](./LICENSE).