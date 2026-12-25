(* BSIM7_066.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 66) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153680824112850 ops=62613718 p=12 *)
Lemma bsim_066_00 : halts (TM_from_str "1RB0RC_1LC0RG_0LE1LD_1LC0LB_1LF0LA_1LG---_1RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62613734). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203590082508850 ops=62629093 p=12 *)
Lemma bsim_066_01 : halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RB0LC_1RF0RC_0LG0RG_1RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62629109). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=811899523908309 ops=62792627 p=12 *)
Lemma bsim_066_02 : halts (TM_from_str "1RB1RA_0RC0RG_1LD1LE_0LE0LD_1RA0RF_0LC---_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62792643). vm_cast_no_check (eq_refl (Some true)). Qed.
