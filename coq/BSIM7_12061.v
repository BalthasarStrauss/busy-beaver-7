(* BSIM7_12061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48658559443334 ops=36234155 p=12 *)
Lemma bsim_12061_00 : halts (TM_from_str "1RB1RF_1RC1LA_1RD0RG_1RE0RA_1LF1RA_1LB0LF_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36234171). vm_cast_no_check (eq_refl (Some true)). Qed.
