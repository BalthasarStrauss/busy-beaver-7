(* BSIM7_2156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13365375073 ops=9809834 p=12 *)
Lemma bsim_2156_00 : halts (TM_from_str "1RB0RC_1LC1RE_0LF1RD_0LG1LB_0RB1LF_1RG0LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9809850). vm_cast_no_check (eq_refl (Some true)). Qed.
