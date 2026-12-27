(* BSIM7_6460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=40008623080709 ops=31032837 p=10 *)
Lemma bsim_6460_00 : ~ halts (TM_from_str "1RB0LF_1RC0RB_1LD1RC_1LA1LE_1LC0LD_0RG---_1LG1LC") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 31032853). vm_cast_no_check (eq_refl (Some false)). Qed.
