(* BSIM7_4913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114349406424690 ops=25724011 p=12 *)
Lemma bsim_4913_00 : halts (TM_from_str "1RB0RD_1RC0LE_1RD---_1LE0RE_1RF1RA_0LG1LF_0LB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25724027). vm_cast_no_check (eq_refl (Some true)). Qed.
