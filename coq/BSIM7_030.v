(* BSIM7_030.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 30) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83656199404567 ops=34342108 p=7 *)
Lemma bsim_030_00 : halts (TM_from_str "1RB0LF_1LC1RD_0LE0LD_0RC1LG_1LA---_0LD1LE_1LA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18326011720659 ops=34370236 p=12 *)
Lemma bsim_030_01 : halts (TM_from_str "1RB1RD_1LC0RA_0LD0LB_0RE1RF_1LA0LE_0RG---_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34370252). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2015146909607 ops=34492637 p=12 *)
Lemma bsim_030_02 : halts (TM_from_str "1RB0RC_0LC1RB_1RF1RD_0RE---_0RB1RA_1LG0LF_0RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34492653). vm_cast_no_check (eq_refl (Some true)). Qed.
