(* BSIM7_13622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78391785686403 ops=21623752 p=12 *)
Lemma bsim_13622_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD0RB_0RA0LE_0LC1LF_1LG---_0LD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21623768). vm_cast_no_check (eq_refl (Some true)). Qed.
