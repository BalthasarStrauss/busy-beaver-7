(* BSIM7_574.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 574) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125699889621 ops=48052831 p=12 *)
Lemma bsim_574_00 : halts (TM_from_str "1RB1LF_0RC0RD_1LA1LE_0RE1RD_1LC1RF_0LG0LD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48052847). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83792400774 ops=48052935 p=12 *)
Lemma bsim_574_01 : halts (TM_from_str "1RB1LF_1LC0RE_1LA1LD_1LC1RF_1LD1RE_0LG0RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48052951). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=83815089085 ops=48053585 p=12 *)
Lemma bsim_574_02 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RD_0LE1LD_1RF1LF_0RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48053601). vm_cast_no_check (eq_refl (Some true)). Qed.
