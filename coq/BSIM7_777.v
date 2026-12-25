(* BSIM7_777.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 777) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18486323922491 ops=41435340 p=12 *)
Lemma bsim_777_00 : halts (TM_from_str "1RB0LD_0RC0LC_1RD0RE_1LA0LD_1RA1RF_0RF1RG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41435356). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45892219554 ops=41436020 p=7 *)
Lemma bsim_777_01 : halts (TM_from_str "1RB1LG_1RC1RF_0RD0LC_1LE1RE_1LC1RA_---1LD_1RA0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 41436036). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30821435844977 ops=41514173 p=8 *)
Lemma bsim_777_02 : halts (TM_from_str "1RB0LD_1LC1RF_---1RD_1RE1LD_0RA1LA_1RC0RG_1LE1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41514189). vm_cast_no_check (eq_refl (Some true)). Qed.
