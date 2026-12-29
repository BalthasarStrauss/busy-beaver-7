(* BSIM7_13392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081204480363 ops=31153190 p=12 *)
Lemma bsim_13392_00 : halts (TM_from_str "1RB0RF_0LC1LB_1RD1LA_0RE0RD_1RB1RD_0LG1LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31153206). vm_cast_no_check (eq_refl (Some true)). Qed.
