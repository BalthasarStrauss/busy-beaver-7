(* BSIM7_813.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184680168161 ops=1547596 p=12 *)
Lemma bsim_813_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1RF0LC_1RE1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184680168183 ops=1547596 p=12 *)
Lemma bsim_813_01 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1RF0LC_1RE1LF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121660265 ops=1547596 p=12 *)
Lemma bsim_813_02 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_0LF0LC_1LA0RC_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
