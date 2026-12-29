(* BSIM7_14333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30660339353222 ops=21469209 p=12 *)
Lemma bsim_14333_00 : halts (TM_from_str "1RB---_0RC0LB_1LD1LF_0LE1RA_1LB1RF_1RG0RD_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21469225). vm_cast_no_check (eq_refl (Some true)). Qed.
