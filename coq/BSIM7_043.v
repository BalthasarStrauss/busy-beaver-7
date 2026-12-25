(* BSIM7_043.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 43) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92649758725606 ops=44016505 p=12 *)
Lemma bsim_043_00 : halts (TM_from_str "1RB0LA_0RC1RD_1LC1LA_1RB1RE_1RF0RB_0RG---_1RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44016521). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152678941554314 ops=44070630 p=12 *)
Lemma bsim_043_01 : halts (TM_from_str "1RB0LF_1RC0RA_1RD0RG_0RE0RD_1RF0LF_1LA0LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44070646). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117086512645 ops=44777988 p=12 *)
Lemma bsim_043_02 : halts (TM_from_str "1RB0RE_1RC1LG_0RD1LE_1LB---_0LG0LF_1RA0LC_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44778004). vm_cast_no_check (eq_refl (Some true)). Qed.
