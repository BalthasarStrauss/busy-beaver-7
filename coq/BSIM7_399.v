(* BSIM7_399.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65380504502174 ops=22326282 p=12 *)
Lemma bsim_399_00 : halts (TM_from_str "1RB1LC_1LC0RB_0LF1LD_1RE---_1LF0RE_1LG0LB_1LA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22326298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18102156616357 ops=23626055 p=12 *)
Lemma bsim_399_01 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_1LC0LD_0RF1RF_1RC0RG_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23626071). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101418071506 ops=28142133 p=12 *)
Lemma bsim_399_02 : halts (TM_from_str "1RB0RF_1RC0RA_1LD0LC_---0LE_1LF1LE_1RG0LE_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28142149). vm_cast_no_check (eq_refl (Some true)). Qed.
