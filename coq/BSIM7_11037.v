(* BSIM7_11037.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11037) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11108227284409 ops=23123180 p=12 *)
Lemma bsim_11037_00 : halts (TM_from_str "1RB1RD_0LC0RB_1RA1LC_1RB0LE_1RB1LF_1LG0LE_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23123196). vm_cast_no_check (eq_refl (Some true)). Qed.
