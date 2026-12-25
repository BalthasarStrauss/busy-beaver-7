(* BSIM7_797.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 797) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12118023639698 ops=22844164 p=12 *)
Lemma bsim_797_00 : halts (TM_from_str "1RB1RC_1RC1LB_1RD1RE_0LB0RD_1LG0LF_0LA1LE_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844180). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=41899698456837 ops=22995560 p=7 *)
Lemma bsim_797_01 : halts (TM_from_str "1RB0LA_1RC1LE_1RD1RF_1LE0RC_1LD1LA_0RG1RE_1RA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22995576). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33913945742314 ops=23060615 p=12 *)
Lemma bsim_797_02 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LF_1LF1LE_0LC0LA_1RG0RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23060631). vm_cast_no_check (eq_refl (Some true)). Qed.
