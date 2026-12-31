(* BSIM7_17059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49264787820 ops=20974449 p=12 *)
Lemma bsim_17059_00 : halts (TM_from_str "1RB1RC_0LC1RF_0RA1LD_1RE0LA_0LB1RD_1LG0RG_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20974465). vm_cast_no_check (eq_refl (Some true)). Qed.
