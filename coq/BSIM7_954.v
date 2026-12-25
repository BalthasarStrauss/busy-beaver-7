(* BSIM7_954.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572709876529 ops=22086644 p=12 *)
Lemma bsim_954_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LC1RD_1RA1LE_1LF0LD_1RD1RD_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=69382456493 ops=22088203 p=12 *)
Lemma bsim_954_01 : halts (TM_from_str "1RB1LA_0RC0RD_1LD1LE_0LE1LG_0RA0LF_0LB0LC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22088219). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=24123581657861 ops=22146974 p=12 *)
Lemma bsim_954_02 : halts (TM_from_str "1RB1RC_1LC0LG_1RD0LB_0LE0RE_0RC1RF_1RA---_1LA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22146990). vm_cast_no_check (eq_refl (Some true)). Qed.
