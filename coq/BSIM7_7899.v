(* BSIM7_7899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106123351090 ops=33566546 p=8 *)
Lemma bsim_7899_00 : halts (TM_from_str "1RB0RG_1LC0LF_0RD0LB_1RA1RE_1RD---_1LC0RD_1RF1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33566562). vm_cast_no_check (eq_refl (Some true)). Qed.
