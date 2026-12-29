(* BSIM7_1280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367657743459 ops=2359293 p=12 *)
Lemma bsim_1280_00 : halts (TM_from_str "1RB1LC_1LC0RF_1RD0LC_1RE0RG_0LA0LB_1RA1RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2359309). vm_cast_no_check (eq_refl (Some true)). Qed.
