(* BSIM7_14634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15424580305614 ops=25549245 p=8 *)
Lemma bsim_14634_00 : halts (TM_from_str "1RB0LF_0LC0RD_1LA1RD_1RE0LB_1RC1LC_---1LG_1LA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25549261). vm_cast_no_check (eq_refl (Some true)). Qed.
