(* BSIM7_2681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28649573415 ops=19362034 p=6 *)
Lemma bsim_2681_00 : halts (TM_from_str "1RB0RF_1LC1RA_0RD0LC_0LB1RE_0RA1RG_1RA1RC_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 19362050). vm_cast_no_check (eq_refl (Some true)). Qed.
