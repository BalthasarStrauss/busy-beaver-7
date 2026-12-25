(* BSIM7_634.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 634) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4895221209124 ops=21371973 p=8 *)
Lemma bsim_634_00 : halts (TM_from_str "1RB1RA_0LC0RA_0LD1LC_1RA1LE_1LG1LF_1RC0LE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21371989). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101015575552457 ops=21502978 p=12 *)
Lemma bsim_634_01 : halts (TM_from_str "1RB0RC_0RC0LD_1LD1RC_0LE0RG_1RE1LF_0RB1RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21502994). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=56415064636524 ops=21609684 p=12 *)
Lemma bsim_634_02 : halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_0RE1RF_1RB1RC_0RG1LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21609700). vm_cast_no_check (eq_refl (Some true)). Qed.
