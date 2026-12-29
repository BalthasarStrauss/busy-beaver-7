(* BSIM7_039.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 39) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18999845342 ops=306494 p=12 *)
Lemma bsim_039_00 : halts (TM_from_str "1RB0LA_1LC1RD_---1LA_1LB0RE_1RF0RA_1RA0RG_0RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 306510). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11723390082 ops=307798 p=9 *)
Lemma bsim_039_01 : halts (TM_from_str "1RB1RG_1LC0RB_1RD0LC_1RE1RA_0LF1LB_---1LE_0RE1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 307814). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11723390081 ops=307798 p=9 *)
Lemma bsim_039_02 : halts (TM_from_str "1RB1RG_1LC0RB_1RD0LC_1RE1RA_0LF1LB_---1LE_0RF1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 307814). vm_cast_no_check (eq_refl (Some true)). Qed.
