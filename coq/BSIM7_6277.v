(* BSIM7_6277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34029170233676 ops=23501242 p=12 *)
Lemma bsim_6277_00 : halts (TM_from_str "1RB1RG_1RC1LB_1LD1LA_0RA0LE_0LC1LF_1LG---_1LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23501258). vm_cast_no_check (eq_refl (Some true)). Qed.
