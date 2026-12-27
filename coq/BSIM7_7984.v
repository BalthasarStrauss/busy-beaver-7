(* BSIM7_7984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66991981080425 ops=20543788 p=12 *)
Lemma bsim_7984_00 : halts (TM_from_str "1RB1LF_1RC0RF_1RD1RA_1LE0RG_---1LB_1LC0LF_1RC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20543804). vm_cast_no_check (eq_refl (Some true)). Qed.
