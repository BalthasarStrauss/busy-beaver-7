(* BSIM7_6854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24412048208 ops=27587530 p=10 *)
Lemma bsim_6854_00 : halts (TM_from_str "1RB0LA_0LC0RF_0LD1LB_1RD1LE_1LG0LB_0LG0RA_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27587546). vm_cast_no_check (eq_refl (Some true)). Qed.
