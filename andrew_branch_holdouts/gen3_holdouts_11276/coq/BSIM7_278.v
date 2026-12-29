(* BSIM7_278.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270585497640 ops=977952 p=12 *)
Lemma bsim_278_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497642 ops=977952 p=12 *)
Lemma bsim_278_01 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977968). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65154807969 ops=1097506 p=12 *)
Lemma bsim_278_02 : halts (TM_from_str "1RB0LD_0RC0RG_0RD1RC_1LE1RF_1LF0LE_1RC0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1097522). vm_cast_no_check (eq_refl (Some true)). Qed.
