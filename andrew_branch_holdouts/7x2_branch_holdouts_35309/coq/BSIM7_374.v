(* BSIM7_374.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 374) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31779663143 ops=693282 p=12 *)
Lemma bsim_374_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE1RG_0LA0LB_1RA1RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44490393153 ops=693282 p=12 *)
Lemma bsim_374_01 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1LE1RD_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=44490393155 ops=693282 p=12 *)
Lemma bsim_374_02 : halts (TM_from_str "1RB1LD_1LC0RF_0LB1RA_1RE0LD_0RC0RG_1LE1RD_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
