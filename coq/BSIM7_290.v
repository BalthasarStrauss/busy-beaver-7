(* BSIM7_290.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193175531940373 ops=31911613 p=12 *)
Lemma bsim_290_00 : halts (TM_from_str "1RB---_0RC0RG_1LD1RD_0LE0RG_1LF1RE_1RA0LF_1RF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=167380274164 ops=48018567 p=12 *)
Lemma bsim_290_01 : halts (TM_from_str "1RB1RF_1LC0LA_1RA1RD_---1RE_0RB1LG_1LB1RG_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018583). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=138726053924 ops=56280773 p=12 *)
Lemma bsim_290_02 : halts (TM_from_str "1RB1LD_1LC1LD_1RE0LD_0LB1RG_1RF1RC_---1RB_0RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56280789). vm_cast_no_check (eq_refl (Some true)). Qed.
