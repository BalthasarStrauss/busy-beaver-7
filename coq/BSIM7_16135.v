(* BSIM7_16135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35704621174139 ops=20351229 p=12 *)
Lemma bsim_16135_00 : halts (TM_from_str "1RB0RB_1LC1RA_0LE0RD_---1LB_1RC1LF_1RB1LG_0LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20351245). vm_cast_no_check (eq_refl (Some true)). Qed.
