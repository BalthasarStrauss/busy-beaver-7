(* BSIM7_2772.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2772) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23934086201 ops=33476744 p=8 *)
Lemma bsim_2772_00 : halts (TM_from_str "1RB1RC_1LC0RE_0RG0LD_1RE0LF_1LD0RA_0LC0LF_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33476760). vm_cast_no_check (eq_refl (Some true)). Qed.
