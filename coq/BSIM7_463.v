(* BSIM7_463.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081233839676 ops=30609553 p=12 *)
Lemma bsim_463_00 : halts (TM_from_str "1RB0LG_1LC0RE_1LA0RD_---1LC_1RC1RF_0RB1LF_0LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30609569). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83221429494 ops=31417829 p=12 *)
Lemma bsim_463_01 : halts (TM_from_str "1RB1RC_1LC0LA_0RA0LD_1LE0LA_1RF1RG_0LB1RE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31417845). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19791152677398 ops=33027882 p=12 *)
Lemma bsim_463_02 : halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_0LB1LF_1LA0LF_0LC1RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33027898). vm_cast_no_check (eq_refl (Some true)). Qed.
