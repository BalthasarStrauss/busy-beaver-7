(* BSIM7_092.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 92) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=3875525371 ops=411916 p=9 *)
Lemma bsim_092_00 : ~ halts (TM_from_str "1RB0LC_1RC1RD_0LA1LA_1RE1LB_0RF1RG_1LB0RA_0RA---") c0.
Proof. apply (accel_nonhalts _ 9 (N.to_nat 200000) 411932). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=27400518307 ops=416364 p=12 *)
Lemma bsim_092_01 : halts (TM_from_str "1RB1LF_1RC0RG_1LD1RE_---1LE_0RB0RA_1RA0LF_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 416380). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=22482210451 ops=418534 p=12 *)
Lemma bsim_092_02 : halts (TM_from_str "1RB1LA_1RC0RC_1LD1RE_1RF0LC_0LD0RG_0RA1RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 418550). vm_cast_no_check (eq_refl (Some true)). Qed.
