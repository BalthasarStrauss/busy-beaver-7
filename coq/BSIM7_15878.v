(* BSIM7_15878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38004592291261 ops=23718789 p=12 *)
Lemma bsim_15878_00 : halts (TM_from_str "1RB0LE_1RC1LD_1RD0RC_1LE1LF_0LB0RB_1LG1RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23718805). vm_cast_no_check (eq_refl (Some true)). Qed.
