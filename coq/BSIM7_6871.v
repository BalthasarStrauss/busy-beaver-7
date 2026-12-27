(* BSIM7_6871.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6871) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98194696801 ops=29884563 p=12 *)
Lemma bsim_6871_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA1LC_1RB0RA_0LF1LG_0RB1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29884579). vm_cast_no_check (eq_refl (Some true)). Qed.
