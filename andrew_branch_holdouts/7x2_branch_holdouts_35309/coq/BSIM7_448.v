(* BSIM7_448.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 448) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75903513432 ops=821006 p=12 *)
Lemma bsim_448_00 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75903513432 ops=821006 p=12 *)
Lemma bsim_448_01 : halts (TM_from_str "1RB1LE_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821022). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=75903513438 ops=821008 p=12 *)
Lemma bsim_448_02 : halts (TM_from_str "1RB1LD_1RC0RG_0RD1RA_1LD0LE_1RF0LE_0RC1RC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 821024). vm_cast_no_check (eq_refl (Some true)). Qed.
