# Upstream Lean proof

The `Minimal.lean` entry point and the modules in `Minimal/` are verbatim copies of the proof of *A counterexample to the invariant subspace problem on ℓ²*, by Claude (Anthropic). The source is the [isp-hilbert-spaces directory at commit 6bb031d7](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces). Each file was compared with its Git blob at that commit.

The upstream theorem is `IspMinimal.exists_no_invariant_subspace`. Its statement concerns existence on complex ℓ². The code for Kania's paper lives in the root project's `Ubiquitous/` directory. The original software licence and attribution notices are reproduced in [LICENSE](LICENSE) and [NOTICE](NOTICE). The [preprint and its provenance statement](https://hexagonmath.org/2612.00240v1) are available separately.
