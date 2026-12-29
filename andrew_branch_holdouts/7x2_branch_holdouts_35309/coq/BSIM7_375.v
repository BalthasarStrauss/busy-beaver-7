(* BSIM7_375.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44490393163 ops=693282 p=12 *)
Lemma bsim_375_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1LE1RD_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135028163 ops=693282 p=12 *)
Lemma bsim_375_01 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1RA1RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38135028165 ops=693282 p=12 *)
Lemma bsim_375_02 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1RA1RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
