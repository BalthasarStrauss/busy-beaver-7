(* BSIM7_3829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154779363572758 ops=26525729 p=7 *)
Lemma bsim_3829_00 : halts (TM_from_str "1RB1LA_0RC1RB_1RD0LE_1LC1RG_1LF1LA_1RD0LF_0RB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 26525745). vm_cast_no_check (eq_refl (Some true)). Qed.
