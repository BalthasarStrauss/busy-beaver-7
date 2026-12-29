(* BSIM7_860.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153900273623 ops=1547596 p=12 *)
Lemma bsim_860_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_---1LF_1RG1LF_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679687705 ops=1547596 p=12 *)
Lemma bsim_860_01 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_---1LF_1RG1LF_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679687705 ops=1547596 p=12 *)
Lemma bsim_860_02 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_1RE0LE_---1LF_1RG1LF_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
