(* BSIM7_620.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214223927920 ops=68570151 p=12 *)
Lemma bsim_620_00 : halts (TM_from_str "1RB1RG_1LC1LD_1RE1LD_0LB0LF_---1RC_0LA1RG_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68570167). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=218562671161 ops=68586247 p=12 *)
Lemma bsim_620_01 : halts (TM_from_str "1RB1RD_1LC1RA_0LD1LC_1LE1LG_1RF0LA_---0RE_0LB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68586263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=218562697861 ops=68586247 p=12 *)
Lemma bsim_620_02 : halts (TM_from_str "1RB1RD_1LC1RA_1RD1LC_1LF1LE_0LB0LD_1RG0LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68586263). vm_cast_no_check (eq_refl (Some true)). Qed.
