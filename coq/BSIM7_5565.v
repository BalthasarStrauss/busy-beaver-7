(* BSIM7_5565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9431054776995 ops=24895221 p=12 *)
Lemma bsim_5565_00 : halts (TM_from_str "1RB---_1RC1LE_0RD1RC_0RE0RC_1LA1LF_1LG0RC_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24895237). vm_cast_no_check (eq_refl (Some true)). Qed.
