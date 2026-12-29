(* BSIM7_13948.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13948) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69033358849049 ops=23160934 p=12 *)
Lemma bsim_13948_00 : halts (TM_from_str "1RB---_1RC1LE_0RD0LG_1RE0RF_1LF0LF_0LB0RB_1LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23160950). vm_cast_no_check (eq_refl (Some true)). Qed.
