(* BSIM7_2147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039657107029 ops=30403447 p=12 *)
Lemma bsim_2147_00 : halts (TM_from_str "1RB0LE_0LC0RF_1LA1RD_1RC---_0LG0LF_1RG1LG_0RB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30403463). vm_cast_no_check (eq_refl (Some true)). Qed.
