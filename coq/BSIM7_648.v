(* BSIM7_648.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197094349334398 ops=26784490 p=12 *)
Lemma bsim_648_00 : halts (TM_from_str "1RB0RG_0LC1LA_---1RD_1RE0LE_1LC1LF_1RG0LD_1RA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26784506). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9735494854744 ops=27083432 p=12 *)
Lemma bsim_648_01 : halts (TM_from_str "1RB0LD_0RC0LC_1RD1RE_1LA1RG_0LF1LF_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27083448). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46905487616381 ops=27355472 p=9 *)
Lemma bsim_648_02 : halts (TM_from_str "1RB1LG_1RC0LF_0LD1RA_0LE1LD_1LB0LD_---0RA_1LC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27355488). vm_cast_no_check (eq_refl (Some true)). Qed.
