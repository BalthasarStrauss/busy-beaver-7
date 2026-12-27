(* BSIM7_9342.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9342) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=228800085296 ops=41925823 p=12 *)
Lemma bsim_9342_00 : halts (TM_from_str "1RB0RD_1RC1RA_1RD---_1LE1RF_0LF0LA_1LB1LG_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41925839). vm_cast_no_check (eq_refl (Some true)). Qed.
