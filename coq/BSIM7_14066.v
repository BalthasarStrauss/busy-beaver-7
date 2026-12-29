(* BSIM7_14066.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14066) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=313825776967 ops=22592429 p=8 *)
Lemma bsim_14066_00 : halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_0LF---_0LB0LG_0LG0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22592445). vm_cast_no_check (eq_refl (Some true)). Qed.
