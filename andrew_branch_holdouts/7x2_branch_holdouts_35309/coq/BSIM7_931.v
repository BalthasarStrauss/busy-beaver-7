(* BSIM7_931.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=247683910504 ops=1570254 p=12 *)
Lemma bsim_931_00 : halts (TM_from_str "1RB---_1RC0RA_0RD1RB_1RE1RF_1RF0RB_1LG0LF_1RE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1570270). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=214754921331 ops=1587782 p=10 *)
Lemma bsim_931_01 : halts (TM_from_str "1RB0LC_1RC0RD_1LD1RE_1LF1LE_0RA0LD_1RG0LC_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 1587798). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=214754265875 ops=1587782 p=10 *)
Lemma bsim_931_02 : halts (TM_from_str "1RB0LC_1RC0RD_1LD1RE_1LF1LE_0RA0LD_1RG0RA_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 1587798). vm_cast_no_check (eq_refl (Some true)). Qed.
