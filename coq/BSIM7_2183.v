(* BSIM7_2183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99070033766412 ops=30796303 p=10 *)
Lemma bsim_2183_00 : halts (TM_from_str "1RB1RA_0LC1RC_0RA0RD_1RE---_1RF0RG_1LG0LF_1RA0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30796319). vm_cast_no_check (eq_refl (Some true)). Qed.
