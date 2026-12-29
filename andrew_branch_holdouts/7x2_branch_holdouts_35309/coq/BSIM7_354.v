(* BSIM7_354.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10149345323 ops=678491 p=6 *)
Lemma bsim_354_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_0RG1LE_1LF0RG_1LB0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 678507). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149345323 ops=678491 p=6 *)
Lemma bsim_354_01 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LG1LE_1LF0RG_1LB0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 678507). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149345323 ops=678491 p=6 *)
Lemma bsim_354_02 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1RG1LE_1LF0RG_1LB0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 678507). vm_cast_no_check (eq_refl (Some true)). Qed.
