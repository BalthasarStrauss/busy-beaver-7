(* BSIM7_11025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44124893917574 ops=22076510 p=3 *)
Lemma bsim_11025_00 : halts (TM_from_str "1RB0LC_1RC---_1RD0LA_0RE0LG_1RF0LB_1LG0RB_1RA0LF") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22076526). vm_cast_no_check (eq_refl (Some true)). Qed.
