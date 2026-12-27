(* BSIM7_8356.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8356) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737605798744 ops=39213447 p=12 *)
Lemma bsim_8356_00 : halts (TM_from_str "1RB0RG_1RC---_1RD0RA_1LD0LE_0LF0LD_1RF0RC_0RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39213463). vm_cast_no_check (eq_refl (Some true)). Qed.
