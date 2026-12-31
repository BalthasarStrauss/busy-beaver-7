(* BSIM7_16625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4414612154408 ops=22519804 p=12 *)
Lemma bsim_16625_00 : halts (TM_from_str "1RB---_1RC1RG_1LD0RF_0LF0LE_1LC1LE_0RA0RD_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22519820). vm_cast_no_check (eq_refl (Some true)). Qed.
