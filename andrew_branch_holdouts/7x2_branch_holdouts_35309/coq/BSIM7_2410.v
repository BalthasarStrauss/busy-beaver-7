(* BSIM7_2410.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3251466224291 ops=16242721 p=12 *)
Lemma bsim_2410_00 : halts (TM_from_str "1RB0RG_1RC0RF_1LD0LC_1RE0LC_0RB0LB_1RD0RG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 16242737). vm_cast_no_check (eq_refl (Some true)). Qed.
