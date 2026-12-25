(* BSIM7_945.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176830490829523 ops=32758948 p=12 *)
Lemma bsim_945_00 : halts (TM_from_str "1RB0RA_1LC0LF_1LA0LD_1LE0LA_1LB1LG_0LC0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32758964). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=299957629489819 ops=33318377 p=11 *)
Lemma bsim_945_01 : halts (TM_from_str "1RB1LD_0RC1RA_1RD0RF_0LE0RG_1LC1LE_1RB0LC_---0RA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 33318393). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74927725024472 ops=33334236 p=12 *)
Lemma bsim_945_02 : halts (TM_from_str "1RB0LG_1LC0RE_---1LD_1LA1RE_0RF1RD_1LB1RB_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33334252). vm_cast_no_check (eq_refl (Some true)). Qed.
