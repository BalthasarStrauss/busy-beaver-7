(* BSIM7_121.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 121) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11702086744 ops=447536 p=12 *)
Lemma bsim_121_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD0LC_1RB1LC_0RF0RC_1RA0RC_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447552). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086736 ops=447541 p=12 *)
Lemma bsim_121_01 : halts (TM_from_str "1RB---_1LC0LB_1RD1LB_1RB1RE_0RF0RB_1RG0RB_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11702086734 ops=447541 p=12 *)
Lemma bsim_121_02 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RE0RB_1RF0RB_1RA0RG_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 447557). vm_cast_no_check (eq_refl (Some true)). Qed.
