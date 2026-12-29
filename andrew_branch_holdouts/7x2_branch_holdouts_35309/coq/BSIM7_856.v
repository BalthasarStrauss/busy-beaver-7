(* BSIM7_856.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 856) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900754077 ops=1547596 p=12 *)
Lemma bsim_856_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0RE1LE_---0LF_1RG1LF_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153899793146 ops=1547596 p=12 *)
Lemma bsim_856_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE0LE_1RF1LE_---0LC_1LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679207228 ops=1547596 p=12 *)
Lemma bsim_856_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1LE0LE_1RF1LE_---0LC_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
