(* BSIM7_3767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66334830239 ops=34491139 p=12 *)
Lemma bsim_3767_00 : halts (TM_from_str "1RB1LF_1LC0RG_0RE0RD_---1RC_0RB0LF_1LA1LG_0LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34491155). vm_cast_no_check (eq_refl (Some true)). Qed.
