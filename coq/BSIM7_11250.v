(* BSIM7_11250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131721186323 ops=46712733 p=12 *)
Lemma bsim_11250_00 : halts (TM_from_str "1RB1LA_1LC1RG_---0LD_1RE0LA_0RF0RF_1LF1LD_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46712749). vm_cast_no_check (eq_refl (Some true)). Qed.
