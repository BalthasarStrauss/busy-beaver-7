(* BSIM7_7295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92823591339387 ops=30731437 p=10 *)
Lemma bsim_7295_00 : halts (TM_from_str "1RB0RF_1RC1LD_1LB1RA_1RE0LB_0LE0RC_0RG0RC_---0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30731453). vm_cast_no_check (eq_refl (Some true)). Qed.
