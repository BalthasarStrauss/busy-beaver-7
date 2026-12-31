(* BSIM7_16890.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16890) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103579605943496 ops=23326062 p=12 *)
Lemma bsim_16890_00 : halts (TM_from_str "1RB0LB_0RC0LF_1RD0RA_1RE0RF_1LB1RG_0LA0LD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23326078). vm_cast_no_check (eq_refl (Some true)). Qed.
