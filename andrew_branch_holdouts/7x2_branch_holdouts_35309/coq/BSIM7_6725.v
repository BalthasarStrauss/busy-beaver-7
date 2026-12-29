(* BSIM7_6725.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6725) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=690563632716 ops=187689808 p=6 *)
Lemma bsim_6725_00 : halts (TM_from_str "1RB0RD_1RC0LB_1LD1RA_0RE1LB_1LA0RF_1RG1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 187689824). vm_cast_no_check (eq_refl (Some true)). Qed.
