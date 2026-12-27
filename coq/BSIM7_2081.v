(* BSIM7_2081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61057686454 ops=29825406 p=12 *)
Lemma bsim_2081_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD0LB_1RE1RC_1LF0RC_0LC1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825422). vm_cast_no_check (eq_refl (Some true)). Qed.
