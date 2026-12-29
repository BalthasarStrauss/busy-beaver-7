(* BSIM7_363.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48238576004 ops=692940 p=12 *)
Lemma bsim_363_00 : halts (TM_from_str "1RB---_1RC1LA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 692956). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518731 ops=693282 p=12 *)
Lemma bsim_363_01 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA0RF_1RD1LA_1LB1RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=38134518729 ops=693282 p=12 *)
Lemma bsim_363_02 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1RE_1LA0RF_1RD1LA_1LB1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 693298). vm_cast_no_check (eq_refl (Some true)). Qed.
