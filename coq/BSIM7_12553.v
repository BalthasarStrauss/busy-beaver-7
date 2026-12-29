(* BSIM7_12553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104304383033915 ops=35968738 p=12 *)
Lemma bsim_12553_00 : halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_0LA1LE_1LF0LG_1LB1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35968754). vm_cast_no_check (eq_refl (Some true)). Qed.
