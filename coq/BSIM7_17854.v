(* BSIM7_17854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2735043617415 ops=24948787 p=12 *)
Lemma bsim_17854_00 : halts (TM_from_str "1RB0RD_0RC---_1RD1RE_1LE1RC_0LF0RA_0LG0LD_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24948803). vm_cast_no_check (eq_refl (Some true)). Qed.
