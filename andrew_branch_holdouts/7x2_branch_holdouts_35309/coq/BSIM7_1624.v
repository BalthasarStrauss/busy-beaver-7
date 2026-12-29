(* BSIM7_1624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=561854740676 ops=3785347 p=12 *)
Lemma bsim_1624_00 : halts (TM_from_str "1RB0RG_1LC1LB_1RD0LB_1RF1RE_1RD0RC_0RA0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3785363). vm_cast_no_check (eq_refl (Some true)). Qed.
