(* BSIM7_15243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125245184302916 ops=25408383 p=12 *)
Lemma bsim_15243_00 : halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LE1RF_0LB0RG_1RE---_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25408399). vm_cast_no_check (eq_refl (Some true)). Qed.
