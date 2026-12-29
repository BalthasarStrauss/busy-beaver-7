(* BSIM7_11787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60317727903530 ops=23166749 p=12 *)
Lemma bsim_11787_00 : halts (TM_from_str "1RB1RC_1RC---_1LD0RG_1RA0LE_1LF1LF_1RC0LF_1RD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23166765). vm_cast_no_check (eq_refl (Some true)). Qed.
