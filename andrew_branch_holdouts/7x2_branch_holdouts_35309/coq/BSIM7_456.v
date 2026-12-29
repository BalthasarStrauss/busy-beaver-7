(* BSIM7_456.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35373189523 ops=840733 p=12 *)
Lemma bsim_456_00 : halts (TM_from_str "1RB1LB_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840749). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35373189517 ops=840733 p=12 *)
Lemma bsim_456_01 : halts (TM_from_str "1RB1LC_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840749). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=35373189523 ops=840733 p=12 *)
Lemma bsim_456_02 : halts (TM_from_str "1RB1RC_1RC1RD_0LD0LC_1RE1LC_1RF0RD_0RG---_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 840749). vm_cast_no_check (eq_refl (Some true)). Qed.
