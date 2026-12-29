(* BSIM7_3539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26605940565 ops=30985635 p=12 *)
Lemma bsim_3539_00 : halts (TM_from_str "1RB1RA_1RC1LB_0LD0RA_---1LE_0LC0LF_1LB0LG_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30985651). vm_cast_no_check (eq_refl (Some true)). Qed.
