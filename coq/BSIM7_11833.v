(* BSIM7_11833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31274906069846 ops=28659726 p=12 *)
Lemma bsim_11833_00 : halts (TM_from_str "1RB0LF_0RC0RG_1RD---_1RE1RG_1LF1RA_1RG1LE_0RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28659742). vm_cast_no_check (eq_refl (Some true)). Qed.
