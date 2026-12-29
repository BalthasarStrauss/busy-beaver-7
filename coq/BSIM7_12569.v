(* BSIM7_12569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152855750659639 ops=39931020 p=12 *)
Lemma bsim_12569_00 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LB_1RB0RD_1LF1LG_1RC1LB_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39931036). vm_cast_no_check (eq_refl (Some true)). Qed.
