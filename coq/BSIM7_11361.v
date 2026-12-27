(* BSIM7_11361.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179241342239 ops=47007759 p=12 *)
Lemma bsim_11361_00 : halts (TM_from_str "1RB1LB_1LC0RC_1RD1LC_---1RE_1RA0LF_0RG1LE_1RG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007775). vm_cast_no_check (eq_refl (Some true)). Qed.
