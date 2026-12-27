(* BSIM7_10088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23689359779780 ops=23318651 p=12 *)
Lemma bsim_10088_00 : halts (TM_from_str "1RB0RF_1LC0LB_0LD1LB_1RE0LB_0RA---_0RC0RG_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23318667). vm_cast_no_check (eq_refl (Some true)). Qed.
