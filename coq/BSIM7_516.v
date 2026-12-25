(* BSIM7_516.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 516) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19973084586 ops=25941626 p=12 *)
Lemma bsim_516_00 : halts (TM_from_str "1RB1RG_1RC1RA_0LD0LD_1RE1LD_0LB0RF_1LC1RF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25941642). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66567115672 ops=26099120 p=12 *)
Lemma bsim_516_01 : halts (TM_from_str "1RB0RD_0LC1RA_1RA1LC_1RE1LE_0LF0RG_1LD1LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26099136). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54169327329 ops=26147759 p=12 *)
Lemma bsim_516_02 : halts (TM_from_str "1RB1RE_1RC0LG_0RD0LF_1LD0LA_0LC1RG_1RA1LC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147775). vm_cast_no_check (eq_refl (Some true)). Qed.
