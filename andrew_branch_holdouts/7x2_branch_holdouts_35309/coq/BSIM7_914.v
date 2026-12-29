(* BSIM7_914.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 914) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597839 ops=1547613 p=12 *)
Lemma bsim_914_00 : halts (TM_from_str "1RB0RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597822 ops=1547613 p=12 *)
Lemma bsim_914_01 : halts (TM_from_str "1RB0RG_1LC1RB_1RB0RD_1RA1RE_1LF1RC_0LD0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184686414313 ops=1547616 p=12 *)
Lemma bsim_914_02 : halts (TM_from_str "1RB1LA_1LC0LD_1LD1LA_1LG1LE_1RF0LA_0RD0RF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547632). vm_cast_no_check (eq_refl (Some true)). Qed.
