(* BSIM7_027.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 27) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21654815348864 ops=32702726 p=12 *)
Lemma bsim_027_00 : halts (TM_from_str "1RB0LE_1RC1RA_0RD0RF_0LE1RE_1LA1RC_---0RG_0RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32702742). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28873038873116 ops=32702726 p=12 *)
Lemma bsim_027_01 : halts (TM_from_str "1RB0LF_1RC1RA_0RD0RG_0LE1RE_1LA1RC_0RD1RF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32702742). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=64422468687 ops=32984828 p=12 *)
Lemma bsim_027_02 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1LD_1RE1LC_1LF1LA_1RG1RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32984844). vm_cast_no_check (eq_refl (Some true)). Qed.
