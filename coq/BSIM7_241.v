(* BSIM7_241.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=844425148237949 ops=69345342 p=12 *)
Lemma bsim_241_00 : halts (TM_from_str "1RB1RG_0RC0RB_0RD---_1LD0LE_1RF1LE_0LF1RA_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69345358). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=254118539920 ops=71423386 p=12 *)
Lemma bsim_241_01 : halts (TM_from_str "1RB1RG_0LC0RA_0LD1LC_0RA1LE_1RF0RC_1RB1RE_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71423402). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=443978897847 ops=86407093 p=12 *)
Lemma bsim_241_02 : halts (TM_from_str "1RB1LA_0RC0RG_1LC1RD_1RF1LE_1LF0LA_0LF1LA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86407109). vm_cast_no_check (eq_refl (Some true)). Qed.
