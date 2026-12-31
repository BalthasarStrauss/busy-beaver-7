(* BSIM7_18197.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18197) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9101825316283 ops=21888807 p=8 *)
Lemma bsim_18197_00 : halts (TM_from_str "1RB1RG_1LC0LD_1RE1LD_0LB0RA_---1RF_0RG1RC_0RA0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21888823). vm_cast_no_check (eq_refl (Some true)). Qed.
