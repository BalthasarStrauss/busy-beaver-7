(* BSIM7_17043.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17043) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36498971874 ops=23603966 p=6 *)
Lemma bsim_17043_00 : halts (TM_from_str "1RB0RD_0RC1LE_1RD---_0LB0RD_1LF0LG_1LA0LC_0LA0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 23603982). vm_cast_no_check (eq_refl (Some true)). Qed.
