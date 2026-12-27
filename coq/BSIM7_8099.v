(* BSIM7_8099.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8099) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=274991474424333 ops=35381126 p=12 *)
Lemma bsim_8099_00 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1RE1RD_1LA0RF_1RA0LE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35381142). vm_cast_no_check (eq_refl (Some true)). Qed.
