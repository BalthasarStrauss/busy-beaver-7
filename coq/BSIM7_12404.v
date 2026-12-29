(* BSIM7_12404.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12404) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33653595228112 ops=40034002 p=6 *)
Lemma bsim_12404_00 : halts (TM_from_str "1RB1LC_1RC0LF_1LD0RC_0LE0LA_0RB1LE_1LG---_1LB0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40034018). vm_cast_no_check (eq_refl (Some true)). Qed.
