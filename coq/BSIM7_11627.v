(* BSIM7_11627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136223395484661 ops=41552018 p=7 *)
Lemma bsim_11627_00 : halts (TM_from_str "1RB---_1LC0RC_0LE0RD_0RB1RD_1LF1LA_1RC0LG_0LD0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 41552034). vm_cast_no_check (eq_refl (Some true)). Qed.
