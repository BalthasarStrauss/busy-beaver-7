(* BSIM7_099.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 99) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=8597149492 ops=420612 p=12 *)
Lemma bsim_099_00 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_1RF1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420628). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597542856 ops=420613 p=12 *)
Lemma bsim_099_01 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0RF0LB_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597149504 ops=420613 p=12 *)
Lemma bsim_099_02 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0RF1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420629). vm_cast_no_check (eq_refl (Some false)). Qed.
