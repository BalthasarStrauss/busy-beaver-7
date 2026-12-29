(* BSIM7_584.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65457330634 ops=1228761 p=12 *)
Lemma bsim_584_00 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_---0LE_0LA1LE_1RG0RD_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330634 ops=1228761 p=12 *)
Lemma bsim_584_01 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_---0LE_0LA1LE_1RG1LD_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=65457330634 ops=1228761 p=12 *)
Lemma bsim_584_02 : halts (TM_from_str "1RB0LE_1RC1RB_1LD0RF_---0LE_0LA1LE_1RG1RD_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1228777). vm_cast_no_check (eq_refl (Some true)). Qed.
