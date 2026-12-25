(* BSIM7_749.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923298671062 ops=33065193 p=12 *)
Lemma bsim_749_00 : halts (TM_from_str "1RB1RG_1RC1RF_1LD0RG_---1RE_1LF1LE_0LA0LC_1RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33065209). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=115468044645036 ops=33315629 p=12 *)
Lemma bsim_749_01 : halts (TM_from_str "1RB1LF_1LC0RE_1LD0LB_1LA0LF_1RB0RE_0LB0LG_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33315645). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=85719372337337 ops=33317866 p=10 *)
Lemma bsim_749_02 : halts (TM_from_str "1RB0RD_1RC0RE_0LD1RE_1RA0LC_1LD0RF_0RG1RA_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 33317882). vm_cast_no_check (eq_refl (Some true)). Qed.
