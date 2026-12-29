(* BSIM7_093.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 93) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22482210449 ops=418534 p=12 *)
Lemma bsim_093_00 : halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD1RG_0RA1RF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 418550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 TC steps=8597542832 ops=420611 p=12 *)
Lemma bsim_093_01 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0LG0LB_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420627). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=8597149480 ops=420611 p=12 *)
Lemma bsim_093_02 : ~ halts (TM_from_str "1RB---_1RC1RG_1LD1LE_1RE0LC_1RF0RD_0LG1RA_1RA1RD") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 420627). vm_cast_no_check (eq_refl (Some false)). Qed.
