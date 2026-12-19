# GPU verification in ZetaProver: a feasibility experiment

**Finding (experiment, 2026-12-19):** The measurements below reject offloading the
existing trace or reusing the current CPU checker's state model; they do not
reject a GPU-native proof certificate. Once every formula, term, rule operand
and side condition is explicit, proof validation becomes a collection of local
constraints and need not follow inference order. That is the promising route.
The current script/trace format and corpus do not yet support it, and the
transfer and trust-boundary costs below still apply. The measured prototype is
not a verifier.

## Workload and prototype

The experiment ran the release crates at commit `c2fb4e8`. A temporary Rust
extractor executed all 389 `examples/**/*.zp` and `library/**/*.zp` scripts with
the ordinary CPU kernel, then used the checked execution trace to build 32-byte
records for local `mp` shape checks. This extraction phase was CPU work, and
those proofs had already been accepted; the GPU never established soundness.

All 389 scripts had complete DAGs: 676,272 total checked steps and 85,880 `mp`
nodes. Restricting to `mp` nodes whose two parents and result are all closed
left 28,992 records (4.3% of all steps); the largest contribution from one script
was 952 records. For each record the CPU precomputed the two parent IDs, result
ID and the term IDs needed to test `P`, `→(P,Q)` and `Q`. The one-thread-per-row
GPU predicate checks index bounds, the implication head ID, parent/antecedent
matching and consequent/result matching. It does no sort checking, hypothesis tracking,
freshness checking, rewriting or theory-specific validation. CPU and GPU both
rejected each of four injected corruptions (bad parent bound, wrong implication
head, wrong antecedent, wrong consequent) on the batched records.

Environment: WSL2 kernel 6.18.40.1-microsoft-standard-WSL2, Ryzen 9 9950X,
GeForce RTX 5080 (16 GB), NVIDIA driver 610.47, CUDA 12.8.93. The C++ CPU
baseline and CUDA code were built with optimization enabled (`-O3`,
`-march=native`, `-arch=sm_120`). The same predicate and contiguous input rows
were used for both. CPU timings read warm data already in host memory. GPU
timings include launch, flag reset, result copyback and synchronization; the
upload column also copies the rows host-to-device. Packing, extraction and
building a full term table are excluded, so these are optimistic GPU costs.

## Measurements

Each value is the median of 11 process runs; each process reports the median of
51 timed iterations after 4 warm-ups. Brackets show the range of the 11 process
medians, in microseconds. The 4,194,304-row row is synthetic: the 28,992 real
records are repeated to fill it.

| Rows | CPU predicate | GPU resident | GPU including upload |
|---:|---:|---:|---:|
| 28,992 (real) | 6.33 [6.17, 6.54] | 55.94 [39.46, 135.95] | 80.28 [70.61, 215.30] |
| 4,194,304 (synthetic) | 2,929.83 [2,704.51, 3,257.70] | 206.12 [200.34, 267.99] | 2,946.23 [2,737.37, 3,076.85] |

A separate CUDA-event breakdown put the real-batch host-to-device copy at
roughly 24-30 us and the kernel interval at 28-32 us; the corresponding resident
wall time was about 40-56 us. At four million rows the kernel interval was about
0.18-0.22 ms while the host-to-device copy was about 2.54-2.8 ms. WSL scheduling
caused occasional large outliers, which is why the table reports medians and
ranges rather than one run.

At the real batch size the GPU is about 8.8 times slower than CPU when data is
already resident, and about 12.7 times slower including upload. Four million
rows is roughly 6.2 times the entire corpus and 145 times the eligible batch;
there the resident GPU predicate is about 14 times faster, but upload makes the
total essentially tie the CPU. The measurement isolates a cheap comparison,
not whole-proof verification. A full checker would also have to represent and
validate terms, and would still need the CPU for the difficult rules.

## What the DAG is and is not

[DAG reconstruction](../crates/zeta-syntax/src/proof_dag.rs#L17-L52) consumes an
already checked trace. The [CLI](../crates/zeta-cli/src/main.rs#L772-L785) emits
node IDs, names, rule labels, parents and closed flags, plus a root and exports.
Provenance may be unavailable. Even a complete graph lacks typed rule operands,
term definitions and exact hypothesis sets. Changing the antecedent of an `mp`
can preserve every edge and closed flag. Reachability measures potential
parallelism, not validity or sort independence. The real input to a parallel
kernel would therefore have to capture primitive calls and term data at
execution time, and validate arena boundaries, ownership and parent ordering.

## GPU-native certificates: promising, not yet measured

The local-checking model is sound in principle. Enumerate proof nodes so every
premise reference points to an earlier node; validate every formula/term node,
every local rule relation, assumption-set update, theory condition and the
closed final root. Induction on the node index then gives the theorem. Checking
node i does not have to wait for node i-1's verdict. This differs from the
measured extraction, which started from already checked results.

A complete certificate would need:

- An acyclic term/formula table with node kinds, arities, exact child
  references, atom declarations, sorts/theories and a target formula identity.
  ZP's kernel has no binders, but applications are variadic, so a binary
  `left/right` encoding is only one possible representation.
- Proof nodes with rule tags, earlier premise references, conclusions and
  hypothesis sets. Imports and macros must be compiled to primitive rules.
- Explicit sort/type annotations or a locally checkable type derivation. ZP's
  current sort checker carries persistent parameter sorts and unification
  rollback state; annotations would replace that state machine, but polymorphic
  constant instances and the one-sort rule for each parameter still need proof.
- Explicit assumption sets with locally checked union/removal, ending closed;
  free-variable evidence for freshness; and witness steps for rewriting,
  substitution, quantifier instantiation and, hardest of all, set mode checks.

Safety is part of the predicate: bounds-check every index before dereferencing
it, reject unknown rule tags, require acyclic references, and verify that
bucketed nodes cover every original node exactly once. A missing bucket would
silently skip a proof obligation. Per-rule SoA buckets reduce divergence and
loads, but precomputed per-node hints are useful only when the verifier checks
them against the canonical tables.

Integer-only local kernels fit GPU execution well. The open question is the
complete end-to-end cost: typed formulas and rule operands add bytes and random
accesses, while PCIe transfer, staging and launches remain. A 16 GB card also
cannot hold a billion 32-byte records at once, so capacity and chunking matter.
A prototype should first define a CPU reference predicate for a complete local
rule subset, reject malformed certificates adversarially, then map rule buckets
to CUDA and measure parsing, compilation, upload and validation together.

## Trust boundary

Keep CUDA, its driver bindings and all buffer decoding outside the
[trusted crate](../crates/zeta-core/src/lib.rs#L1-L17). Only the CPU kernel may
construct [opaque derivations](../crates/zeta-core/src/kernel.rs#L238-L251).
Preserve [sort checking and reuse](../crates/zeta-core/src/kernel.rs#L742-L765),
theory guards, hypothesis tracking and [final closure](../crates/zeta-core/src/kernel.rs#L2182-L2195).
Never import a device verdict as a theorem. A GPU pass after CPU replay removes
no replay work. An authoritative GPU certificate validator is a different trust
model: acceptance would depend on the CUDA runtime, driver, GPU, compiler and
host marshalling. That can be a deliberate engineering choice, but those
components become part of the trusted computing base without a machine-checked
correctness argument. Use deterministic kernels and keep a CPU reference
implementation; on failure, disagreement or unsupported input, replay on CPU
and report the discrepancy. Differential tests reduce implementation bugs but
do not prove the driver or hardware correct.

The two local predicates suitable for an experiment are [modus ponens](../crates/zeta-core/src/kernel.rs#L1853-L1895)
(check parent propositions `P` and `→(P,Q)`, result `Q`) and [conjunction projections](../crates/zeta-core/src/kernel.rs#L2992-L3004)
(match `→(∧(P,Q),P)` or `→(∧(P,Q),Q)`, including heads and arities). Frozen
claims allow parallel local checks, not independent derivation of parent facts.
Leave open-set unions, discharge, freshness, rewriting, sort transactions and
[set schema validation](../crates/zeta-core/src/mode.rs) to the CPU.

## Cost accounting and next steps

NVIDIA's guidance on [coalescing](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#coalesced-access-to-global-memory),
[warp divergence](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#branching-and-divergence) and
[batching transfers](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#data-transfer-between-host-and-device)
matches the bottleneck here: a serial verifier must budget packing, upload,
launches, device work, download, synchronization and result handling, and also
count the complete CPU replay. For a [timing comparison](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#using-cuda-gpu-timers),
use synchronized host time for end-to-end cost and CUDA events only to attribute
device work.

For the current script/trace format, a CPU optimization or an untrusted GPU
proof-search assistant remains the practical target. A GPU-native certificate
validator is a separate research project: it changes the accepted artifact
from an execution trace to a self-contained proof certificate. It is worth
prototyping on a complete local-rule subset; the first milestone should be a
CPU reference predicate and end-to-end measurements, not kernel-only throughput.
