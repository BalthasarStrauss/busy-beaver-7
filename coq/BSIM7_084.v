(* BSIM7_084.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 84) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123808382741257 ops=79186736 p=8 *)
Lemma bsim_084_00 : halts (TM_from_str "1RB1RG_1RC0RB_1LD0LC_1RE0LC_1RA1RF_0RE0RC_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 79186752). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=231145253311 ops=79359360 p=12 *)
Lemma bsim_084_01 : halts (TM_from_str "1RB0LE_1RC0RG_1RD1LE_0LE---_1LA1LF_1LA0LA_0RB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79359376). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=607790074443451 ops=79672692 p=12 *)
Lemma bsim_084_02 : halts (TM_from_str "1RB0LG_1LC0RA_0RD0LB_1RA0LE_1LF---_0LD0RD_0RC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79672708). vm_cast_no_check (eq_refl (Some true)). Qed.
