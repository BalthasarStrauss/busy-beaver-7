(* BSIM7_10036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429251712683 ops=43740792 p=12 *)
Lemma bsim_10036_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LD1LB_1RA1LG_1LC1RF_0RE0RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
