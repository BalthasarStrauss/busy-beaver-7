(* BSIM7_391.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 391) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83815114538 ops=48052990 p=12 *)
Lemma bsim_391_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD1RF_0LB0LE_1RA1LE_0RG0LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48053006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108359956656 ops=51875464 p=12 *)
Lemma bsim_391_01 : halts (TM_from_str "1RB1LF_1LC1RE_0RD0LB_---1RA_0LA0RD_1LA0RG_0RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51875480). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=169377262189 ops=52144036 p=12 *)
Lemma bsim_391_02 : halts (TM_from_str "1RB0LF_1RC1RA_0LD1RE_1LB1LD_1RG1RA_0LB1LA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52144052). vm_cast_no_check (eq_refl (Some true)). Qed.
