(* BSIM7_246.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13452506158 ops=504534 p=12 *)
Lemma bsim_246_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE0LG_1RF1LE_1LE0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 504550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13452506160 ops=504534 p=12 *)
Lemma bsim_246_01 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 504550). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27856740739 ops=506375 p=12 *)
Lemma bsim_246_02 : halts (TM_from_str "1RB---_1RC0RC_0RD1RB_1RE1LF_1RF0RC_1LD1RG_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 506391). vm_cast_no_check (eq_refl (Some true)). Qed.
