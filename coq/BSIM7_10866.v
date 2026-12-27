(* BSIM7_10866.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10866) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=416970755461591 ops=45676370 p=12 *)
Lemma bsim_10866_00 : halts (TM_from_str "1RB1RF_1RC1RA_0LC0RD_1RE---_1LE1RA_1LG0RE_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45676386). vm_cast_no_check (eq_refl (Some true)). Qed.
