(* BSIM7_325.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 325) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138534736019129 ops=33044055 p=12 *)
Lemma bsim_325_00 : halts (TM_from_str "1RB1LB_1LC0LA_0LG1RD_1RE0LC_0RF0RE_1LF1LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33044071). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66720010635551 ops=33553827 p=12 *)
Lemma bsim_325_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD0RD_1RE1LA_0LA1LE_1LG---_1LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33553843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=50672968853 ops=42945551 p=12 *)
Lemma bsim_325_02 : halts (TM_from_str "1RB0RA_1RC1RE_1LD0RA_1LE1LB_1RB0LF_1LG1LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42945567). vm_cast_no_check (eq_refl (Some true)). Qed.
