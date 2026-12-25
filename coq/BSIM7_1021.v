(* BSIM7_1021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61528678119455 ops=37942928 p=12 *)
Lemma bsim_1021_00 : halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1RC1RA_1LD0LF_0LG0LF_1LE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37942944). vm_cast_no_check (eq_refl (Some true)). Qed.
