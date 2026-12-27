(* BSIM7_10207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203143783670261 ops=43740792 p=12 *)
Lemma bsim_10207_00 : halts (TM_from_str "1RB1RC_0RC1LE_1LD1RF_1LE0LG_0LA0LB_0RC0RF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
