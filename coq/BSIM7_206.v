(* BSIM7_206.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19299531858120 ops=20114790 p=12 *)
Lemma bsim_206_00 : halts (TM_from_str "1RB0RB_0RC0LC_1RD0RF_1LE1RA_1LF0LE_1RD1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20114806). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=81339809610596 ops=28207371 p=12 *)
Lemma bsim_206_01 : halts (TM_from_str "1RB0LC_0RC1RC_1RD0RB_1LE0RC_1LA1LF_0LC1LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28207387). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71147387099 ops=29766508 p=12 *)
Lemma bsim_206_02 : halts (TM_from_str "1RB0LE_1LC1RA_0LE0RD_1RG1LB_1LF1LA_1RC1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29766524). vm_cast_no_check (eq_refl (Some true)). Qed.
