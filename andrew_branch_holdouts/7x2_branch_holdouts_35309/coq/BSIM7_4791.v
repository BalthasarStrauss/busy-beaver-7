(* BSIM7_4791.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4791) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17904894692777 ops=63724524 p=6 *)
Lemma bsim_4791_00 : halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0LB0LE_1LF0LC_1LC0LG_0LF1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 63724540). vm_cast_no_check (eq_refl (Some true)). Qed.
