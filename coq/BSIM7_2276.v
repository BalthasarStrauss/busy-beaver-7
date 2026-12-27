(* BSIM7_2276.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2276) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50734345505843 ops=31860024 p=12 *)
Lemma bsim_2276_00 : halts (TM_from_str "1RB0RD_0LC0LB_1LD1LB_0RE1RD_1LB1RF_1LD0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31860040). vm_cast_no_check (eq_refl (Some true)). Qed.
