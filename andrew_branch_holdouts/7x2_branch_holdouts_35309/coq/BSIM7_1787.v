(* BSIM7_1787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1711149262160 ops=5621715 p=12 *)
Lemma bsim_1787_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LE_0RA0RF_1RD0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 5621731). vm_cast_no_check (eq_refl (Some true)). Qed.
