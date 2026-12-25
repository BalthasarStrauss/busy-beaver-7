(* BSIM7_065.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 65) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=566042289566401 ops=61915499 p=12 *)
Lemma bsim_065_00 : halts (TM_from_str "1RB1LC_1LA1RC_1LD1LG_0LB1LE_0LD1LF_1RC0RF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 61915515). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1853398588359 ops=62484204 p=8 *)
Lemma bsim_065_01 : halts (TM_from_str "1RB0RF_1LC1RG_---1RD_1RA1RE_1LE1LF_0LD0RB_0RD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 62484220). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=228251749234141 ops=62538719 p=10 *)
Lemma bsim_065_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LE1LD_1LC1RG_1LF0LD_1RB0LF_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 62538735). vm_cast_no_check (eq_refl (Some true)). Qed.
