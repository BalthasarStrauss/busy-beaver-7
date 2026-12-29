(* BSIM7_035.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 35) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=13235347730 ops=300569 p=12 *)
Lemma bsim_035_00 : ~ halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_1RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300585). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 TC steps=13235347730 ops=300569 p=12 *)
Lemma bsim_035_01 : ~ halts (TM_from_str "1RB0LA_1LC1RD_1RG1LA_1RF0RE_1LB0RC_1RA0RF_1RG---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 300585). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=30065625142 ops=326003 p=12 *)
Lemma bsim_035_02 : halts (TM_from_str "1RB0LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326019). vm_cast_no_check (eq_refl (Some true)). Qed.
