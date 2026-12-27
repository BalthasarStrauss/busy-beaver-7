(* BSIM7_5666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=113685346583796 ops=35870301 p=4 *)
Lemma bsim_5666_00 : halts (TM_from_str "1RB1LB_1RC0LA_1RD0LF_1RE0RA_1LF0RC_1RG1LC_0RF---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 35870317). vm_cast_no_check (eq_refl (Some true)). Qed.
