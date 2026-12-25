(* BSIM7_837.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 837) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4154077846949 ops=44194377 p=3 *)
Lemma bsim_837_00 : halts (TM_from_str "1RB0LC_0RC0LE_1LD0LB_1LA1LG_1RF1RE_1LC0RE_---0RB") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 44194393). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20378845956731 ops=44285577 p=8 *)
Lemma bsim_837_01 : halts (TM_from_str "1RB0RA_1LC1RA_1LE1LD_1LE1RG_0LF1LG_1LA0LC_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44285593). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13585933113222 ops=44285577 p=8 *)
Lemma bsim_837_02 : halts (TM_from_str "1RB1RF_0RC1RG_1RD0RA_1LE0LD_1RA1LD_1RB0RA_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 44285593). vm_cast_no_check (eq_refl (Some true)). Qed.
