(* BSIM7_350.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11098862513 ops=675317 p=7 *)
Lemma bsim_350_00 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_---1LB_0RC0RF_0RA1RG_0RA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 675333). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11099049940 ops=675317 p=7 *)
Lemma bsim_350_01 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_---1LB_0RD0RF_0RA1RG_0LA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 675333). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11098862512 ops=675317 p=7 *)
Lemma bsim_350_02 : halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_---1LB_0RD0RF_0RA1RG_0RA1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 675333). vm_cast_no_check (eq_refl (Some true)). Qed.
