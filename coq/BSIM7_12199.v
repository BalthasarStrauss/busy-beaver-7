(* BSIM7_12199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=866245356787 ops=36805262 p=10 *)
Lemma bsim_12199_00 : halts (TM_from_str "1RB---_1RC0RD_0LD0LE_1RG1LB_1LC0LF_1RE0RA_0RF1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36805278). vm_cast_no_check (eq_refl (Some true)). Qed.
