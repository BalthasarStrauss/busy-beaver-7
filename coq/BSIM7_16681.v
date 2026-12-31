(* BSIM7_16681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53431691302790 ops=21376582 p=12 *)
Lemma bsim_16681_00 : halts (TM_from_str "1RB0LB_1RC0RG_1RD0RA_1RE0LD_1LF0RF_1LB1LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21376598). vm_cast_no_check (eq_refl (Some true)). Qed.
