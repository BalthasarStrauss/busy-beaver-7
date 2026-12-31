(* BSIM7_16637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18102144582464 ops=22538473 p=12 *)
Lemma bsim_16637_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_1RB0RD_0LF1LF_1LB0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22538489). vm_cast_no_check (eq_refl (Some true)). Qed.
