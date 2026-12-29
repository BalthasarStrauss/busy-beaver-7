(* BSIM7_14559.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14559) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39712492443613 ops=25364350 p=7 *)
Lemma bsim_14559_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LF1LD_0LE---_1LA1LE_0RG0LG_1RD1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25364366). vm_cast_no_check (eq_refl (Some true)). Qed.
