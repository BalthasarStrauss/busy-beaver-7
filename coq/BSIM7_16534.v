(* BSIM7_16534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75714853472546 ops=22210517 p=12 *)
Lemma bsim_16534_00 : halts (TM_from_str "1RB1RE_0RC1RG_1RD0RB_0LA0LB_1LF0RD_0LA0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22210533). vm_cast_no_check (eq_refl (Some true)). Qed.
