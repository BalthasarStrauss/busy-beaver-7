(* BSIM7_2453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34315188682560 ops=33878334 p=12 *)
Lemma bsim_2453_00 : halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_0RB1RD_1LF0LB_---1LG_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33878350). vm_cast_no_check (eq_refl (Some true)). Qed.
