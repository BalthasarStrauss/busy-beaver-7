(* BSIM7_4657.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4657) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48112806180509 ops=23732675 p=7 *)
Lemma bsim_4657_00 : halts (TM_from_str "1RB1LC_1RC0RE_0LD0RB_---1RE_0LF1LE_1RB1LG_1LB1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23732691). vm_cast_no_check (eq_refl (Some true)). Qed.
