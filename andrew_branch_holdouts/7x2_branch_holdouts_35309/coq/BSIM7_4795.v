(* BSIM7_4795.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16674236032 ops=886090 p=7 *)
Lemma bsim_4795_00 : halts (TM_from_str "1RB---_0RC0LA_1LD1RB_1LE0LF_1RF1RE_1RC0LG_0LD1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 886106). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16674236032 ops=886090 p=7 *)
Lemma bsim_4795_01 : halts (TM_from_str "1RB---_0RC1LA_1LD1RB_1LE0LF_1RF1RE_1RC0LG_0LD1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 886106). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=31541763390 ops=1476804 p=12 *)
Lemma bsim_4795_02 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1RC_0RB0RE_0RB0RF_0RG0LF_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1476820). vm_cast_no_check (eq_refl (Some true)). Qed.
