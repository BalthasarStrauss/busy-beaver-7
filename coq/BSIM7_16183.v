(* BSIM7_16183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760756347345 ops=20760785 p=12 *)
Lemma bsim_16183_00 : halts (TM_from_str "1RB0LA_1LB1RC_1RD1RC_0RE1RF_0LF1RE_1LA0RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
