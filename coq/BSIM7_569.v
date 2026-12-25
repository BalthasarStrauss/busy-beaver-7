(* BSIM7_569.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83724182853 ops=48019096 p=12 *)
Lemma bsim_569_00 : halts (TM_from_str "1RB1LF_1LC1RB_1LA1LD_1LC1RE_0LC0RD_0LG1LD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167357566516 ops=48019554 p=12 *)
Lemma bsim_569_01 : halts (TM_from_str "1RB0LC_1LC1RG_1RE0RD_1LC1LB_---1RF_1RA1LG_0RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83746929972 ops=48019554 p=12 *)
Lemma bsim_569_02 : halts (TM_from_str "1RB0RB_1LA1LC_1LA1RD_0RF0LE_1RG1LD_---1RE_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48019570). vm_cast_no_check (eq_refl (Some true)). Qed.
