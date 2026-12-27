(* BSIM7_9878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176068095597738 ops=43240663 p=10 *)
Lemma bsim_9878_00 : halts (TM_from_str "1RB0LB_1LC0LA_1LE1RD_0RB0RD_1LF1LG_1RA0RE_0LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43240679). vm_cast_no_check (eq_refl (Some true)). Qed.
