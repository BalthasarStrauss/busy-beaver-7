(* BSIM7_10817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8473914207341 ops=45412927 p=9 *)
Lemma bsim_10817_00 : halts (TM_from_str "1RB1LC_1LA0RD_0LB0LG_1RE1RA_0RE1RF_---1LB_0LC0LA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 45412943). vm_cast_no_check (eq_refl (Some true)). Qed.
