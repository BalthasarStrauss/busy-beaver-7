(* BSIM7_015.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56691082602600 ops=25614200 p=7 *)
Lemma bsim_015_00 : halts (TM_from_str "1RB---_1LC0LF_1RG0LD_0LE1LA_0RF1RC_1LG0RG_0LB0RE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25614216). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32819434002271 ops=25970063 p=12 *)
Lemma bsim_015_01 : halts (TM_from_str "1RB1RC_0RC1RG_1LD0RA_0LE1RE_---1LF_0LG0LF_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54130639490 ops=26147761 p=12 *)
Lemma bsim_015_02 : halts (TM_from_str "1RB1RA_1LC1RG_0LE1RD_1LF0RB_---0LD_1RA1LD_0LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147777). vm_cast_no_check (eq_refl (Some true)). Qed.
