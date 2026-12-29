(* BSIM7_4146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112318309508949 ops=45550675 p=12 *)
Lemma bsim_4146_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1LB_0LF0LA_1LB0RD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45550691). vm_cast_no_check (eq_refl (Some true)). Qed.
