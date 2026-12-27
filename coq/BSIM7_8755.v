(* BSIM7_8755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43512555204271 ops=40496489 p=8 *)
Lemma bsim_8755_00 : halts (TM_from_str "1RB0LE_1LC1RG_0RA1RD_---1LE_1RC1LF_0LE1RD_1RD0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
