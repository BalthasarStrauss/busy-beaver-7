(* BSIM7_10020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143761134469 ops=43740792 p=12 *)
Lemma bsim_10020_00 : halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_1LC0RA_1RF0LG_0RB0RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
