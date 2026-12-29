(* BSIM7_508.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11142395682 ops=954141 p=9 *)
Lemma bsim_508_00 : halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LC0LD_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11885276098 ops=954141 p=9 *)
Lemma bsim_508_01 : halts (TM_from_str "1RB0RF_1LC0LG_0LE1LD_1LC0LD_1LF1LG_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11142395685 ops=954141 p=9 *)
Lemma bsim_508_02 : halts (TM_from_str "1RB0RF_1LC0RB_0LE1LD_1LC0LD_1LF0LG_1RA0RF_0LD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954157). vm_cast_no_check (eq_refl (Some true)). Qed.
