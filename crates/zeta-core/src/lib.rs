//! ZetaProver trusted kernel.
//!
//! This crate is deliberately small and dependency-free.  It contains:
//!
//! * a hash-consed term arena ([`term`]),
//! * the opaque [`kernel::Thm`] type,
//! * the inference rules ([`kernel::Kernel::mp`], [`kernel::Kernel::rewrite`],
//!   [`kernel::Kernel::rewrite_at`], [`kernel::Kernel::forall_intro`],
//!   [`kernel::Kernel::assume`], [`kernel::Kernel::deduct`],
//!   [`kernel::Kernel::close`]),
//! * the built-in axiom schemas, including successor recursion for `+`,
//! * the sort reconstruction that gates every theorem-producing rule
//!   ([`sort`]).
//!
//! Everything outside this crate — parsing, pretty-printing, proof scripts, the
//! CLI, test helpers — is untrusted.  A bug there can make the tool reject a
//! valid proof, but it cannot make the kernel accept an invalid one.
//!
//! ```
//! use zeta_core::Kernel;
//!
//! let mut k = Kernel::new();
//! let c = k.consts();
//! let plus0 = k.ax_plus_0().unwrap();         // ⊢ ∀x. natp x → x + 0 = x
//! let pred = k.plus_zero_pred();
//! let inst = k.ax_forall_inst(pred, c.zero).unwrap(); // ⊢ (∀P) → P 0
//! let p = k.mp(&plus0, &inst).unwrap();       // ⊢ P 0
//! assert_eq!(
//!     k.rpn(p.prop()),
//!     "(→ natp (= (+ 0 C) I Φ) 0 Φ)"
//! );
//! ```
//!
//! The remaining rewrite steps that turn `P 0` into `0 + 0 = 0` are shown in
//! `crates/zeta-core/tests/plus_zero.rs`; the first genuine induction proof,
//! including `assume`/`deduct`, is in `crates/zeta-core/tests/induction.rs`.

#![forbid(unsafe_code)]

pub mod error;
mod gvn;
pub mod kernel;
mod mode;
mod sort;
pub mod term;

pub use error::{Error, ErrorKind};
pub use gvn::GvnStats;
pub use kernel::{Consts, Frame, Kernel, Theory, Thm};
pub use term::{Arena, AtomId, TermId};
