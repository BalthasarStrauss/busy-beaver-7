(* BSIM7_14560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59655578610402 ops=25366439 p=10 *)
Lemma bsim_14560_00 : halts (TM_from_str "1RB---_0LC0LB_1RF1LD_1RE0LG_1LB0RC_0RD1RA_1RD0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25366455). vm_cast_no_check (eq_refl (Some true)). Qed.
