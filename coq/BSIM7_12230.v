(* BSIM7_12230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63737721795 ops=39389073 p=12 *)
Lemma bsim_12230_00 : halts (TM_from_str "1RB0RB_1RC1LF_1LD1LE_---1LC_0LF0RG_1RA0LG_1LF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39389089). vm_cast_no_check (eq_refl (Some true)). Qed.
