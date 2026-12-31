(* BSIM7_16334.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16334) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14447916674587 ops=21411316 p=10 *)
Lemma bsim_16334_00 : halts (TM_from_str "1RB0LA_1LB1RC_1RE0LD_1LA0LD_0RF1RA_1RG1LG_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21411332). vm_cast_no_check (eq_refl (Some true)). Qed.
