(* BSIM7_274.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773918547907 ops=29471582 p=12 *)
Lemma bsim_274_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LG0RD_0RD1LE_1LF---_0LC0LE_1RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471598). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203590095534170 ops=62629093 p=12 *)
Lemma bsim_274_01 : halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1LC0LD_1RF0RD_0LF0RA_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62629109). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=97909864353 ops=68103111 p=12 *)
Lemma bsim_274_02 : halts (TM_from_str "1RB0RA_1LC1LF_1LE0LD_1LB1LG_1RB0LA_1RC1RA_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68103127). vm_cast_no_check (eq_refl (Some true)). Qed.
