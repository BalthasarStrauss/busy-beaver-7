(* BSIM7_4426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108724298978807 ops=52438727 p=12 *)
Lemma bsim_4426_00 : halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_---0RA_0RF0RA_0LD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52438743). vm_cast_no_check (eq_refl (Some true)). Qed.
