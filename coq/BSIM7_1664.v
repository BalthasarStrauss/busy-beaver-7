(* BSIM7_1664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21468878328776 ops=23644110 p=12 *)
Lemma bsim_1664_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC0LG_1LF---_0RD0LA_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23644126). vm_cast_no_check (eq_refl (Some true)). Qed.
