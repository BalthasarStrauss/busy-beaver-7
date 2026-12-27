(* BSIM7_1788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61811878589245 ops=26192736 p=6 *)
Lemma bsim_1788_00 : halts (TM_from_str "1RB---_1LC0RB_0LD0LB_1RA0LE_0RA0LF_0LG0RC_1RG0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26192752). vm_cast_no_check (eq_refl (Some true)). Qed.
