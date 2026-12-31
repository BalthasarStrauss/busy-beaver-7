(* BSIM7_17004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10098403965145 ops=23123180 p=12 *)
Lemma bsim_17004_00 : halts (TM_from_str "1RB1RD_0LC0RB_1RA1LC_1RB0LE_1LC1LF_1LG0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23123196). vm_cast_no_check (eq_refl (Some true)). Qed.
