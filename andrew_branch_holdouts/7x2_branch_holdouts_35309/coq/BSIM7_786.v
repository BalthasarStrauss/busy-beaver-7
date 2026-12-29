(* BSIM7_786.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 786) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184685613383 ops=1526277 p=12 *)
Lemma bsim_786_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC1RG_1RA1RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184684492275 ops=1526277 p=12 *)
Lemma bsim_786_01 : halts (TM_from_str "1RB1LD_1LC0RG_---0LD_1RE0LD_0RF1RC_0LB1RA_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597727 ops=1526277 p=12 *)
Lemma bsim_786_02 : halts (TM_from_str "1RB1LD_1LC0RG_---0LD_1RE0LD_0RF1RC_0LB1RA_1RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1526293). vm_cast_no_check (eq_refl (Some true)). Qed.
