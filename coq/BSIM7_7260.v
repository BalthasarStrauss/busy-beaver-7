(* BSIM7_7260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56932052418 ops=25457880 p=12 *)
Lemma bsim_7260_00 : halts (TM_from_str "1RB1LF_1RC1RD_0LD1RB_0RB1LE_0LA0LB_1LG0RB_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25457896). vm_cast_no_check (eq_refl (Some true)). Qed.
