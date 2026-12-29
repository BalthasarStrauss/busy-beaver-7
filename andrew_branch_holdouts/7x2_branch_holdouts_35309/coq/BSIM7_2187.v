(* BSIM7_2187.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2187) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12155758010 ops=10106461 p=12 *)
Lemma bsim_2187_00 : halts (TM_from_str "1RB1RG_0RC1RB_0LD1RE_1LE---_1LF0LB_0RA1LE_1RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10106477). vm_cast_no_check (eq_refl (Some true)). Qed.
