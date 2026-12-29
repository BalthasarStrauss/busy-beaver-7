(* BSIM7_11902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36730119554371 ops=33697604 p=12 *)
Lemma bsim_11902_00 : halts (TM_from_str "1RB---_1LC1LE_1LE0RD_1RC1RD_0LG1LF_1LB0LC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33697620). vm_cast_no_check (eq_refl (Some true)). Qed.
