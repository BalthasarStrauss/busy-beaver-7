(* BSIM7_16212.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16212) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31165251655581 ops=20893889 p=12 *)
Lemma bsim_16212_00 : halts (TM_from_str "1RB0RG_1LC0LB_1RD0LB_0RF1RE_1RE0RC_1RA0LC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20893905). vm_cast_no_check (eq_refl (Some true)). Qed.
