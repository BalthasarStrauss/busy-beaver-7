(* BSIM7_120.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95033852560322 ops=54411082 p=12 *)
Lemma bsim_120_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA1LE_1LC0LB_1LF1RB_0RD0LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54411098). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54356516600241 ops=61892213 p=12 *)
Lemma bsim_120_01 : halts (TM_from_str "1RB0LD_0RC0LF_1RD0LA_0LE1RF_0LF1LE_0RG1RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61892229). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=444063796696566 ops=68223740 p=12 *)
Lemma bsim_120_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LD1RD_1LE0RC_1RA0LF_0RB0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68223756). vm_cast_no_check (eq_refl (Some true)). Qed.
