(* BSIM7_832.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900914209 ops=1547596 p=12 *)
Lemma bsim_832_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0RE1LE_---1LF_1LG0LC_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900914209 ops=1547596 p=12 *)
Lemma bsim_832_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0RE1LE_---1LF_1LG0LC_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153900273599 ops=1547596 p=12 *)
Lemma bsim_832_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_0RE1LE_---1LF_1LG0LC_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
