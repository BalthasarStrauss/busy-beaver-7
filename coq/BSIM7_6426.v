(* BSIM7_6426.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6426) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22641410888 ops=25566088 p=12 *)
Lemma bsim_6426_00 : halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB1RC_0LB0LF_---1LG_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25566104). vm_cast_no_check (eq_refl (Some true)). Qed.
