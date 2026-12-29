(* BSIM7_852.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184679687667 ops=1547596 p=12 *)
Lemma bsim_852_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_1RE0LC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679687669 ops=1547596 p=12 *)
Lemma bsim_852_01 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_1RE0LC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184679687671 ops=1547596 p=12 *)
Lemma bsim_852_02 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE1LG_1RF1LE_1RE0LC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547612). vm_cast_no_check (eq_refl (Some true)). Qed.
