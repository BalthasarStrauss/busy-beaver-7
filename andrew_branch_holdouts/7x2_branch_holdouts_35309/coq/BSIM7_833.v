(* BSIM7_833.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184680168157 ops=1547596 p=12 *)
Lemma bsim_833_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0RE1LE_---1LF_1RG0LC_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900433739 ops=1547596 p=12 *)
Lemma bsim_833_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF0RA_1LE0LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900433753 ops=1547596 p=12 *)
Lemma bsim_833_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE0LG_1RF0RA_1LE0LC_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
