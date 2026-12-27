(* BSIM7_7701.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7701) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23469440536634 ops=28268406 p=12 *)
Lemma bsim_7701_00 : halts (TM_from_str "1RB0LB_1RC0RF_1LD1RE_1RB0LA_0RC---_0LC1RG_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28268422). vm_cast_no_check (eq_refl (Some true)). Qed.
