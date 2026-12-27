(* BSIM7_9162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320586562603 ops=31851767 p=12 *)
Lemma bsim_9162_00 : halts (TM_from_str "1RB0RF_1LB0LC_0LD1LC_1RE0RG_1RA---_0RB0RC_0RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31851783). vm_cast_no_check (eq_refl (Some true)). Qed.
