(* BSIM7_2007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=9254396660 ops=8151352 p=12 *)
Lemma bsim_2007_00 : ~ halts (TM_from_str "1RB0RG_0RC1LF_1LD0RF_1RD0RE_1LC1RB_1RA0LE_0RC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 8151368). vm_cast_no_check (eq_refl (Some false)). Qed.
