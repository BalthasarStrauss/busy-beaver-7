(* BSIM7_579.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108371039470 ops=51814504 p=12 *)
Lemma bsim_579_00 : halts (TM_from_str "1RB0RC_0RC1RA_1RD1LF_1LE0RC_0LC0LE_0LG---_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51814520). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108396856387 ops=51814504 p=12 *)
Lemma bsim_579_01 : halts (TM_from_str "1RB1LG_1RC0LG_0LD0RG_---0RE_1RF1LG_1LB1LG_0LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51814520). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=246831518014 ops=51824325 p=12 *)
Lemma bsim_579_02 : halts (TM_from_str "1RB1RD_0RC1RD_0RD0LE_1LE1LF_1RA0LA_1RG0LD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51824341). vm_cast_no_check (eq_refl (Some true)). Qed.
