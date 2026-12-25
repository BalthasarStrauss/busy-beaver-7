(* BSIM7_557.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96686297489 ops=39466920 p=12 *)
Lemma bsim_557_00 : halts (TM_from_str "1RB1RE_0LC1RF_1RD1LC_0LE0RE_1RA1LD_0RG1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39466936). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116638471501 ops=39693550 p=8 *)
Lemma bsim_557_01 : halts (TM_from_str "1RB1LF_1RC---_0RD0RE_1LE1RC_1RA0LD_1LG0LA_1RE1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39693566). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=166723480574 ops=41012355 p=12 *)
Lemma bsim_557_02 : halts (TM_from_str "1RB0RD_1LC1LE_1RA1LB_1RB1RE_1LG0LF_1RC1LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41012371). vm_cast_no_check (eq_refl (Some true)). Qed.
