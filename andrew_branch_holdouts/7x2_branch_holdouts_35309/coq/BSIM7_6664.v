(* BSIM7_6664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14906970667 ops=175811119 p=10 *)
Lemma bsim_6664_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RE_0LF1LC_---1RB_1LA0LG_0LB1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 175811135). vm_cast_no_check (eq_refl (Some true)). Qed.
