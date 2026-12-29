(* BSIM7_6242.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6242) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=14923693951 ops=106354180 p=11 *)
Lemma bsim_6242_00 : ~ halts (TM_from_str "1RB1LD_1RC0RB_1LA0LE_1LC0LA_0LF0RF_0LG---_1RB1RF") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 106354196). vm_cast_no_check (eq_refl (Some false)). Qed.
