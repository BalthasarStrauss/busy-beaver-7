(* BSIM7_482.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16812097968 ops=856769 p=12 *)
Lemma bsim_482_00 : halts (TM_from_str "1RB1LD_1RC0RG_1LA1RF_1RF1LE_1LD0LE_---0RA_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16812097969 ops=856769 p=12 *)
Lemma bsim_482_01 : halts (TM_from_str "1RB1LD_1RC0RG_1LA1RF_1RF1LE_1LD0LE_---0RA_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16812097968 ops=856769 p=12 *)
Lemma bsim_482_02 : halts (TM_from_str "1RB1LD_1RC0RG_1LA1RF_1RF1LE_1LD0LE_---0RA_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 856785). vm_cast_no_check (eq_refl (Some true)). Qed.
