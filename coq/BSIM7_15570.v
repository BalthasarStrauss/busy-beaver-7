(* BSIM7_15570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70100952544 ops=24046850 p=12 *)
Lemma bsim_15570_00 : halts (TM_from_str "1RB0LF_0LC0LG_1RE0RD_1LB1RD_1RA0RC_0RC1LA_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24046866). vm_cast_no_check (eq_refl (Some true)). Qed.
