(* BSIM7_11614.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11614) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=301631234343004 ops=39973481 p=12 *)
Lemma bsim_11614_00 : halts (TM_from_str "1RB---_1RC0LE_0RD0LF_0RE1RB_1RF1LG_1LE1RA_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39973497). vm_cast_no_check (eq_refl (Some true)). Qed.
