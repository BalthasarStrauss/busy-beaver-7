(* BSIM7_9138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22508065689436 ops=29513034 p=8 *)
Lemma bsim_9138_00 : halts (TM_from_str "1RB1RA_1RC1LF_1RD0RB_1LE0RF_0RC0LA_0RG1LB_---0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29513050). vm_cast_no_check (eq_refl (Some true)). Qed.
