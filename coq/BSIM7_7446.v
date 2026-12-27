(* BSIM7_7446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=265823792954051 ops=22282275 p=12 *)
Lemma bsim_7446_00 : halts (TM_from_str "1RB---_1LC0LE_0LD0LB_0LE1RG_1RF0RA_1RG0RD_1RD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22282291). vm_cast_no_check (eq_refl (Some true)). Qed.
