(* BSIM7_317.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13151132005270 ops=22135641 p=9 *)
Lemma bsim_317_00 : halts (TM_from_str "1RB0RG_1RC0LC_1LD1RF_1LB0LE_1LB0LD_0RA0RD_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22135657). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=164995720561436 ops=34120057 p=12 *)
Lemma bsim_317_01 : halts (TM_from_str "1RB0RG_1LC1RA_---0LD_1LE0LF_0RB0LA_1LG0LB_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34120073). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=316199859439 ops=65000952 p=12 *)
Lemma bsim_317_02 : halts (TM_from_str "1RB1LB_1LC0RD_0RE1LD_1RE1LD_---1RF_1RA0LG_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65000968). vm_cast_no_check (eq_refl (Some true)). Qed.
