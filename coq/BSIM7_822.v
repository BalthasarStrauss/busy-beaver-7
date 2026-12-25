(* BSIM7_822.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 822) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29382591646792 ops=36754960 p=12 *)
Lemma bsim_822_00 : halts (TM_from_str "1RB0RF_1LC0RE_0LG0LD_0RE1LG_1RF---_1RA0LC_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36754976). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75338872321 ops=37146701 p=12 *)
Lemma bsim_822_01 : halts (TM_from_str "1RB0LB_1LC1LD_---0RD_0LE1RD_1LA1LF_1LE0RG_0LE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37146717). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=117551138648960 ops=37198216 p=7 *)
Lemma bsim_822_02 : halts (TM_from_str "1RB0RD_0LC---_1LE0RD_1RC0RG_1RA1LF_1LE0LF_1RF1RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198232). vm_cast_no_check (eq_refl (Some true)). Qed.
