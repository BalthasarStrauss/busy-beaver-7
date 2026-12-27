(* BSIM7_9081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20490856326518 ops=22382340 p=12 *)
Lemma bsim_9081_00 : halts (TM_from_str "1RB0LE_0RC1RA_1RD0RC_1LA0LB_1LF0RG_0LF0LA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22382356). vm_cast_no_check (eq_refl (Some true)). Qed.
