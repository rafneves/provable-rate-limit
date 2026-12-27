# Provable Rate Limiter

A formally verified rate limiter in Lean 4, with a working FFI bridge to Go. The goal is not a production rate limiter — it is to answer a concrete question: **what can be formally guaranteed, and where does the guarantee stop?**

## Algorithm

The continuous-state leaky bucket (GCRA) as specified in ITU-T I.371 [Annex A]: a bucket of fixed capacity drains continuously at a fixed rate; each admitted request adds one unit to the level; a request is denied when the bucket is full. The same algorithm governs API rate limiting at Shopify and others.

## What Is Proved

`LeakyBucket/Core.lean` contains only the algorithm, and the theorems about it are in `LeakyBucket/Thm`. The key properties:

- **Safety** ([`Thm/Request.lean`](lean/LeakyBucket/Thm/Request.lean)): the bucket level never exceeds capacity.
- **Liveness** ([`Thm/Request.lean`](lean/LeakyBucket/Thm/Request.lean)): given a `WellConfigured` instance (capacity > 0, leakRate > 0) and sufficient elapsed time, requests are always eventually allowed.

`WellConfigured` makes the liveness precondition explicit: capacity = 0 or leakRate = 0 are valid configurations that immediately deny all requests. The theorem holds only when neither degenerate case is active.


## References

[^1]: ITU-T, "Traffic control and congestion control in B-ISDN," Recommendation I.371, International Telecommunication Union, March 2004. <https://www.itu.int/rec/T-REC-I.371-200403-I/en>

[^2]: Shopify, "REST Admin API rate limits." <https://shopify.dev/docs/api/admin-rest/usage/rate-limits>

## License

See [LICENSE](./LICENSE).