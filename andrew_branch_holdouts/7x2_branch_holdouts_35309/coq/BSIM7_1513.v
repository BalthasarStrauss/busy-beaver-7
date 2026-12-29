(* BSIM7_1513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=310089698224 ops=2765393 p=12 *)
Lemma bsim_1513_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB0RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2765409). vm_cast_no_check (eq_refl (Some true)). Qed.
