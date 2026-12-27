(* BSIM7_4310.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4310) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54932975519929 ops=24947563 p=12 *)
Lemma bsim_4310_00 : halts (TM_from_str "1RB1RC_1LC1RE_1LD1RA_0RB0LD_---1RF_1LB0RG_1RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24947579). vm_cast_no_check (eq_refl (Some true)). Qed.
