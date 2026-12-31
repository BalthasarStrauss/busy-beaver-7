(* BSIM7_16794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18867713697064 ops=21782339 p=12 *)
Lemma bsim_16794_00 : halts (TM_from_str "1RB0RA_1RC1RA_1LD1LE_1LB1RC_---0LF_1RA1LG_0LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21782355). vm_cast_no_check (eq_refl (Some true)). Qed.
