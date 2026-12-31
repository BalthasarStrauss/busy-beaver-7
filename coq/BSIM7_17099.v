(* BSIM7_17099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21468878328812 ops=23644110 p=12 *)
Lemma bsim_17099_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC0LG_1LF---_0RD0LA_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23644126). vm_cast_no_check (eq_refl (Some true)). Qed.
