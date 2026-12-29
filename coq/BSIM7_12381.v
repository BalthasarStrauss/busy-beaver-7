(* BSIM7_12381.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12381) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144285908980 ops=36589999 p=12 *)
Lemma bsim_12381_00 : halts (TM_from_str "1RB0LE_1LC1RF_1LA1RD_1RC1LE_1LG0LB_0RB0RC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36590015). vm_cast_no_check (eq_refl (Some true)). Qed.
