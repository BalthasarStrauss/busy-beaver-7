(* BSIM7_6775.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6775) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1660066994988949 ops=198986695 p=12 *)
Lemma bsim_6775_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_0RB0RF_---0LC_0RE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 198986711). vm_cast_no_check (eq_refl (Some true)). Qed.
