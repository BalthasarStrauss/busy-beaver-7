(* BSIM7_4088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=205891368853436 ops=30351220 p=12 *)
Lemma bsim_4088_00 : halts (TM_from_str "1RB0RC_0RC---_1LD0RF_0LE0LE_1RG1LF_1LC1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30351236). vm_cast_no_check (eq_refl (Some true)). Qed.
