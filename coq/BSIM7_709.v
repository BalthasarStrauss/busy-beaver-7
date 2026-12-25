(* BSIM7_709.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 709) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4852023094125 ops=35071371 p=12 *)
Lemma bsim_709_00 : halts (TM_from_str "1RB---_0RC0LD_1RD1RG_1LE0RA_0LF1LF_0RB0LD_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35071387). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17614003280 ops=35114119 p=12 *)
Lemma bsim_709_01 : halts (TM_from_str "1RB0RE_0RC0LD_1RD0LA_1LB0LE_0LB1RF_1RG---_0RA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35114135). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=82224631855589 ops=35257610 p=12 *)
Lemma bsim_709_02 : halts (TM_from_str "1RB0RC_1LC0RF_1LB1RD_0LE1LD_1RE1RF_0LG0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35257626). vm_cast_no_check (eq_refl (Some true)). Qed.
