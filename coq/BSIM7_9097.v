(* BSIM7_9097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=269807915708 ops=23601358 p=12 *)
Lemma bsim_9097_00 : halts (TM_from_str "1RB0RC_1LC0RG_1LA0LD_1LE---_0LF0LB_0LC0RF_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23601374). vm_cast_no_check (eq_refl (Some true)). Qed.
