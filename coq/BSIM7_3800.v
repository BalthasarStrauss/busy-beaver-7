(* BSIM7_3800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100514314898 ops=23587703 p=9 *)
Lemma bsim_3800_00 : halts (TM_from_str "1RB1LA_0LC0RD_1LE0RD_1RC0RD_1RC1LF_0LG---_0LB1LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23587719). vm_cast_no_check (eq_refl (Some true)). Qed.
