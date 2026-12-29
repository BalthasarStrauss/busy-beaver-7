(* BSIM7_095.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 95) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=8597149480 ops=420611 p=12 *)
Lemma bsim_095_00 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_1RD1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420627). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597542832 ops=420611 p=12 *)
Lemma bsim_095_01 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_1RE0LB_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420627). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597149480 ops=420611 p=12 *)
Lemma bsim_095_02 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_1RE1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420627). vm_cast_no_check (eq_refl (Some false)). Qed.
