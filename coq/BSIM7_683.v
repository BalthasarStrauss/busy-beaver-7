(* BSIM7_683.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42218711595295 ops=24352460 p=12 *)
Lemma bsim_683_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RA_0LE1LC_1LF1LG_1RA---_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24352476). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67779607117 ops=24646889 p=12 *)
Lemma bsim_683_01 : halts (TM_from_str "1RB1LF_1LC1LF_1RD1LB_---0RE_1RF1RE_0LA1RG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24646905). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66046901262276 ops=24888305 p=7 *)
Lemma bsim_683_02 : halts (TM_from_str "1RB0RB_1LC0RA_0LD1LC_1RA0LE_1LF1LE_0LC1LG_---0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24888321). vm_cast_no_check (eq_refl (Some true)). Qed.
