(* BSIM7_10084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58961497048140 ops=23166352 p=12 *)
Lemma bsim_10084_00 : halts (TM_from_str "1RB---_0RC0RB_0RD1RD_1LE1RA_1LF0LE_1RG0LE_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166368). vm_cast_no_check (eq_refl (Some true)). Qed.
