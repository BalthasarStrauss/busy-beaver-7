(* BSIM7_1634.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37739920860 ops=21184907 p=12 *)
Lemma bsim_1634_00 : halts (TM_from_str "1RB0RF_1RC1LB_0RD0LE_1LA0LA_0RF1LC_1RA1RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21184923). vm_cast_no_check (eq_refl (Some true)). Qed.
