(* BSIM7_286.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12216621137 ops=557660 p=12 *)
Lemma bsim_286_00 : halts (TM_from_str "1RB0LC_1RC0LC_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557676). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12216621139 ops=557660 p=12 *)
Lemma bsim_286_01 : halts (TM_from_str "1RB0LC_1RC1LB_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557676). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12216621137 ops=557660 p=12 *)
Lemma bsim_286_02 : halts (TM_from_str "1RB0LC_1RC1LC_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 557676). vm_cast_no_check (eq_refl (Some true)). Qed.
