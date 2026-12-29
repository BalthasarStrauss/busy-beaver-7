(* BSIM7_12617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100930329644 ops=20327137 p=12 *)
Lemma bsim_12617_00 : halts (TM_from_str "1RB0RG_1LC0RF_1RD1LB_1LC1LE_---0LF_0RA0LG_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
