(* BSIM7_11784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17813512873 ops=22859619 p=9 *)
Lemma bsim_11784_00 : halts (TM_from_str "1RB0RB_0LC0RA_1RA1LD_0LE1LG_0RF1LE_1LB0LF_0LF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22859635). vm_cast_no_check (eq_refl (Some true)). Qed.
