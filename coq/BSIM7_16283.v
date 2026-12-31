(* BSIM7_16283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15749441843221 ops=21103914 p=7 *)
Lemma bsim_16283_00 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0RB_1RE0RC_1RF1RC_1LE---_0LC1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21103930). vm_cast_no_check (eq_refl (Some true)). Qed.
