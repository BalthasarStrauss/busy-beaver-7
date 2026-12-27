(* BSIM7_8115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103534158762 ops=35864523 p=9 *)
Lemma bsim_8115_00 : halts (TM_from_str "1RB1LE_1RC---_1LD0RG_1LG0LE_0LC0LF_1RC1LF_0RC1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35864539). vm_cast_no_check (eq_refl (Some true)). Qed.
