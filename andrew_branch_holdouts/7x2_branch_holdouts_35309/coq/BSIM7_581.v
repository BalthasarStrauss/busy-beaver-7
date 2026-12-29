(* BSIM7_581.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 581) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330634 ops=1228761 p=12 *)
Lemma bsim_581_00 : halts (TM_from_str "1RB0LD_1RC1RB_1LA0RE_0LA1LD_1RF1RG_1RF0RA_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330637 ops=1228761 p=12 *)
Lemma bsim_581_01 : halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_0LA1LD_1RF0RC_1RF0RA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330640 ops=1228761 p=12 *)
Lemma bsim_581_02 : halts (TM_from_str "1RB0LE_1RC0RE_1LD0RF_---0LE_0LA1LE_1RG0LD_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.
