# Provable Rate Limiter

A formally verified rate limiter based on the Leaky Bucket algorithm, specified and proved correct in Lean 4.

## Algorithm

This project implements the **continuous-state leaky bucket algorithm** as specified in ITU-T Recommendation I.371 [1] for the Generic Cell Rate Algorithm (GCRA). The standard describes it as "a finite capacity bucket whose real-valued content drains out at a continuous rate of 1 unit of content per time unit and whose content is increased by the increment T for each conforming cell" [1, Annex A, p. 87].

The same algorithm is widely adopted for API rate limiting. Shopify, for instance, uses the leaky bucket to govern all its API traffic: each admitted request adds to a bucket that drains at a fixed rate, and requests are throttled with HTTP 429 when the bucket is full [2].

## References

[1] ITU-T, "Traffic control and congestion control in B-ISDN," Recommendation I.371, International Telecommunication Union, March 2004. Available: [https://www.itu.int/rec/T-REC-I.371-200403-I/en](https://www.itu.int/rec/T-REC-I.371-200403-I/en)

[2] Shopify, "REST Admin API rate limits." Available: [https://shopify.dev/docs/api/admin-rest/usage/rate-limits](https://shopify.dev/docs/api/admin-rest/usage/rate-limits)

## License

See [LICENSE](./LICENSE).
