(* BSIM7_007.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101315859960 ops=22440456 p=11 *)
Lemma bsim_007_00 : halts (TM_from_str "1RB---_0RC1RB_1RD0LC_1LE1RG_1LA1LF_0RC1LD_1LC0RG") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 22440472). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=45269348310 ops=22810506 p=12 *)
Lemma bsim_007_01 : halts (TM_from_str "1RB---_0RC1RG_0LD1RF_1LE1LF_1LA0LF_1LD0LG_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22810522). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33377085140 ops=22985630 p=12 *)
Lemma bsim_007_02 : halts (TM_from_str "1RB1RF_1RC1LB_1RD0RE_1LE0RG_1LF1RA_1LG1LE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22985646). vm_cast_no_check (eq_refl (Some true)). Qed.
