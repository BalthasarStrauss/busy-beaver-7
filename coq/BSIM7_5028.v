(* BSIM7_5028.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5028) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62213410369948 ops=28756508 p=12 *)
Lemma bsim_5028_00 : halts (TM_from_str "1RB1RF_1LC0RE_1RG1LD_1LA0LD_0RA1RC_---1RB_0RB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28756524). vm_cast_no_check (eq_refl (Some true)). Qed.
