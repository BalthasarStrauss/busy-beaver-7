(* BSIM7_8341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106341587951 ops=39135972 p=9 *)
Lemma bsim_8341_00 : halts (TM_from_str "1RB0RD_0LC1RF_1LD1LC_1RE0LB_0RG0RF_0RD1RA_0RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39135988). vm_cast_no_check (eq_refl (Some true)). Qed.
