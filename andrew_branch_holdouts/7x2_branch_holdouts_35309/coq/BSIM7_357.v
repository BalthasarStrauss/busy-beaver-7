(* BSIM7_357.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10148918047 ops=685102 p=6 *)
Lemma bsim_357_00 : halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB0RE_1RG1RF_1RA0LG_---0RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 685118). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=25450905840 ops=685739 p=12 *)
Lemma bsim_357_01 : halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1RG_0LF0LE_1RG1LE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 685755). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=19088252200 ops=685739 p=12 *)
Lemma bsim_357_02 : halts (TM_from_str "1RB---_0RC1LF_0RD1RC_1LE1RG_0LF0LE_1RG1LE_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 685755). vm_cast_no_check (eq_refl (Some true)). Qed.
