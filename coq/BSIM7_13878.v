(* BSIM7_13878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51371756692250 ops=20926454 p=10 *)
Lemma bsim_13878_00 : halts (TM_from_str "1RB0LF_0RC0RA_1LD0RD_1LE0LF_1RB0LD_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20926470). vm_cast_no_check (eq_refl (Some true)). Qed.
