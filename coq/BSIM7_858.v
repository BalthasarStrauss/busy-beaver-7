(* BSIM7_858.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15509164112009 ops=20248556 p=5 *)
Lemma bsim_858_00 : halts (TM_from_str "1RB1RD_1RC0RA_1RD1RG_1LE0RB_---0LF_0LA1RD_0RD1RF") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 20248572). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=142216094803686 ops=20306528 p=12 *)
Lemma bsim_858_01 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RG_---0LF_0RA1LG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105553103687374 ops=20322167 p=10 *)
Lemma bsim_858_02 : halts (TM_from_str "1RB0RB_1LC1RB_1LE1LD_0RE---_1RF0LB_1RG0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
