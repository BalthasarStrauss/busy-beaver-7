(* BSIM7_13109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247390564522545 ops=40436420 p=12 *)
Lemma bsim_13109_00 : halts (TM_from_str "1RB1RF_1RC1LD_1LB1RA_0RE0LB_---0LA_0LG0RC_0RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40436436). vm_cast_no_check (eq_refl (Some true)). Qed.
