(* BSIM7_041.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 41) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5076315570 ops=273402 p=12 *)
Lemma bsim_041_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=5076315574 ops=273402 p=12 *)
Lemma bsim_041_01 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA0RG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 273418). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906519647 ops=1507571 p=12 *)
Lemma bsim_041_02 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0LB1RG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
