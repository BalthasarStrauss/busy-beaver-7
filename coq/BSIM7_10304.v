(* BSIM7_10304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156541830458 ops=43986576 p=12 *)
Lemma bsim_10304_00 : halts (TM_from_str "1RB0LF_1RC0RC_0RD1RA_1LE0LG_0LA---_0LD1LA_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43986592). vm_cast_no_check (eq_refl (Some true)). Qed.
