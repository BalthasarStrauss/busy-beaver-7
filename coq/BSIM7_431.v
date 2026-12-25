(* BSIM7_431.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 431) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16801557596101 ops=53663710 p=8 *)
Lemma bsim_431_00 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0RD_1LE0RC_1LB0LF_---1LE_0LA0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 53663726). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=271857180427944 ops=65648318 p=12 *)
Lemma bsim_431_01 : halts (TM_from_str "1RB0RG_0LC1RF_0RC1RD_1LE0LD_1RB0LD_1RG---_0RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65648334). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=232087176067 ops=66015073 p=12 *)
Lemma bsim_431_02 : halts (TM_from_str "1RB0LD_1LC1LG_1RD0LB_0RF1LE_1LD0RA_1RE1RF_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66015089). vm_cast_no_check (eq_refl (Some true)). Qed.
