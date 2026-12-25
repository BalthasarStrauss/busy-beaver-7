(* BSIM7_114.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 114) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97297251594 ops=67770921 p=12 *)
Lemma bsim_114_00 : halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC0RD_0LF---_0LB1LG_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 67770937). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29881806911 ops=73233655 p=12 *)
Lemma bsim_114_01 : halts (TM_from_str "1RB1LE_1RC1RF_0RD1RC_1RE0LE_0LA0RF_1RB0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 73233671). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1119981499768306 ops=75933124 p=12 *)
Lemma bsim_114_02 : halts (TM_from_str "1RB0RA_1LC0RF_1RA1LD_0LE1LB_0LB0LF_1RG0RC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 75933140). vm_cast_no_check (eq_refl (Some true)). Qed.
