(* BSIM7_2364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115669679769 ops=32845852 p=12 *)
Lemma bsim_2364_00 : halts (TM_from_str "1RB0RC_1LC1LF_1RG1RD_1RC0LE_---1LA_0LE1LB_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32845868). vm_cast_no_check (eq_refl (Some true)). Qed.
