(* BSIM7_2054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82283452165288 ops=29471573 p=12 *)
Lemma bsim_2054_00 : halts (TM_from_str "1RB0LG_0LC0RB_0RG1RD_0LE0LF_1LA0RF_1LD---_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
