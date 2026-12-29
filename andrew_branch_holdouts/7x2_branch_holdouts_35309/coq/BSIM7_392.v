(* BSIM7_392.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29408811565 ops=709675 p=12 *)
Lemma bsim_392_00 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709691). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29408811594 ops=709676 p=12 *)
Lemma bsim_392_01 : halts (TM_from_str "1RB1RE_1LC---_1RA1LD_1LC0LD_0RF0RD_1RG0RD_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 709692). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=48238886606 ops=718825 p=12 *)
Lemma bsim_392_02 : halts (TM_from_str "1RB---_0LC0LG_0RE1RD_1RC0LA_1RF1RG_1RG0RD_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 718841). vm_cast_no_check (eq_refl (Some true)). Qed.
