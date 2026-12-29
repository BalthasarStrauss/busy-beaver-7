(* BSIM7_112.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13373781433 ops=447533 p=12 *)
Lemma bsim_112_00 : halts (TM_from_str "1RB0RD_1RC1RF_1LA0LC_1RE1LE_1LC---_0RG0RC_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086728 ops=447533 p=12 *)
Lemma bsim_112_01 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447549). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086730 ops=447533 p=12 *)
Lemma bsim_112_02 : halts (TM_from_str "1RB0RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447549). vm_cast_no_check (eq_refl (Some true)). Qed.
