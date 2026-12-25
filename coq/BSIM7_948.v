(* BSIM7_948.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48829162499297 ops=20235446 p=12 *)
Lemma bsim_948_00 : halts (TM_from_str "1RB0LE_0RC0RG_0LD0RG_1LA0LG_0LF---_0LG1LF_1LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20235462). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30327042657736 ops=20316674 p=8 *)
Lemma bsim_948_01 : halts (TM_from_str "1RB1LC_0RC1RG_1RD0LC_1RE0RF_1LA0RA_0LE1RA_---0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20316690). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18953269629608 ops=20367129 p=12 *)
Lemma bsim_948_02 : halts (TM_from_str "1RB0RC_1LC1RG_0RE1LD_1RA1LE_0LF1RF_1RD0LD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20367145). vm_cast_no_check (eq_refl (Some true)). Qed.
