(* BSIM7_813.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63724559197953 ops=30796334 p=12 *)
Lemma bsim_813_00 : halts (TM_from_str "1RB0LD_0RC0RB_0LD0RG_1RE0LE_1LF---_0LA1LF_0LG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30796350). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138538789117251 ops=30900402 p=12 *)
Lemma bsim_813_01 : halts (TM_from_str "1RB0RE_0LC0LB_1LG1LD_1RE1LC_1RB1RF_1RD1RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30900418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=55586325466714 ops=30943983 p=12 *)
Lemma bsim_813_02 : halts (TM_from_str "1RB1LA_1LC0LE_1RB0RD_0RG1RE_1LF1RC_0LD0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.
