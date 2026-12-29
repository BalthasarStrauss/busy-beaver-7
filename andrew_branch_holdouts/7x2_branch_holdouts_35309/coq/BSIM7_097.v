(* BSIM7_097.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 97) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=8597149498 ops=420612 p=12 *)
Lemma bsim_097_00 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0RC1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420628). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597542844 ops=420612 p=12 *)
Lemma bsim_097_01 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0RD0LB_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420628). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597149492 ops=420612 p=12 *)
Lemma bsim_097_02 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0RD1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420628). vm_cast_no_check (eq_refl (Some false)). Qed.
