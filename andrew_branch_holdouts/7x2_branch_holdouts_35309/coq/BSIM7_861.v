(* BSIM7_861.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900273624 ops=1547596 p=12 *)
Lemma bsim_861_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_1RF1LE_---0LC_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679687706 ops=1547596 p=12 *)
Lemma bsim_861_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_1RF1LE_---0LC_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340964929 ops=1547596 p=12 *)
Lemma bsim_861_02 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0RB_---0LE_1LA0RF_1LG0LC_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
