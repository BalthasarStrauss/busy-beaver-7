(* BSIM7_405.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28728507165 ops=737523 p=12 *)
Lemma bsim_405_00 : halts (TM_from_str "1RB1LF_0RC0RB_0LD1LA_0LE1LG_1RF1LE_1LE0LC_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 737539). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10200169192 ops=739341 p=12 *)
Lemma bsim_405_01 : halts (TM_from_str "1RB1RD_1LC0RA_---1LA_1RA0RE_1LA0LF_0LG0LB_0LE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 739357). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11333792168 ops=739341 p=12 *)
Lemma bsim_405_02 : halts (TM_from_str "1RB1RF_1LC0RA_---0RD_0LE1LE_1LA0LG_1RA0RE_0LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 739357). vm_cast_no_check (eq_refl (Some true)). Qed.
