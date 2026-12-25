(* BSIM7_438.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=9447720020 ops=4375695 p=12 *)
Lemma bsim_438_00 : ~ halts (TM_from_str "1RB0RC_1LA1RD_---1LB_1RA0RE_0RF0LG_1LA1LE_0LF0LC") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 4375711). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=415004342319 ops=28422053 p=12 *)
Lemma bsim_438_01 : halts (TM_from_str "1RB0RE_0RC1RF_1LD1RA_0LE0LB_1RA0LD_0RA0RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28422069). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56747631745981 ops=40496489 p=8 *)
Lemma bsim_438_02 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC0RF_1LE0RA_---0LA_0RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
