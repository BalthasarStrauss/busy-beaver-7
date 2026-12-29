(* BSIM7_825.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184680168157 ops=1547596 p=12 *)
Lemma bsim_825_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1RF0LC_1RE1LF_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184680168159 ops=1547596 p=12 *)
Lemma bsim_825_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1RF0LC_1RE1LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92341925869 ops=1547596 p=12 *)
Lemma bsim_825_02 : halts (TM_from_str "1RB1LE_1RC0RB_0LD0RB_---1RE_0LF0LG_1LA0RG_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
