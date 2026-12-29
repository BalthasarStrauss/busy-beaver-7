(* BSIM7_882.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153906359500 ops=1547612 p=12 *)
Lemma bsim_882_00 : halts (TM_from_str "1RB0RC_1LA0LG_1RF1RD_1LE1RA_0LC0LE_0LD1RG_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905718888 ops=1547612 p=12 *)
Lemma bsim_882_01 : halts (TM_from_str "1RB0RC_1LA0LG_1RF1RD_1LE1RA_0LC0LE_0LG1RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905879022 ops=1547612 p=12 *)
Lemma bsim_882_02 : halts (TM_from_str "1RB0RC_1LA0LG_1RF1RD_1LE1RA_0LC0LE_1RB1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1547628). vm_cast_no_check (eq_refl (Some true)). Qed.
