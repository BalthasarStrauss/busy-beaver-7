(* BSIM7_506.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49691471346 ops=22379501 p=12 *)
Lemma bsim_506_00 : halts (TM_from_str "1RB1LF_1LC0RC_---0LD_1RE1RG_0LA1RD_0LG0LD_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=99239182905 ops=22709797 p=12 *)
Lemma bsim_506_01 : halts (TM_from_str "1RB1LE_1RC1LG_1LD1RC_---1LA_1LB0RF_0LB1RE_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22709813). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57941166834 ops=22712161 p=12 *)
Lemma bsim_506_02 : halts (TM_from_str "1RB0RE_1RC1RA_1RD0RG_1LE0RC_0LF1LE_1LC1LA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22712177). vm_cast_no_check (eq_refl (Some true)). Qed.
