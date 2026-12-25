(* BSIM7_820.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 820) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99447448316 ops=34921365 p=10 *)
Lemma bsim_820_00 : halts (TM_from_str "1RB1RD_1LC1RA_0RC0LD_0RA0LE_---1LF_0LG1LA_1LC0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34921381). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=34625448020923 ops=35666284 p=12 *)
Lemma bsim_820_01 : halts (TM_from_str "1RB1RA_1RC0RB_0LD1RB_---1LE_0LF1LE_1LG1LD_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=103534158753 ops=35864523 p=9 *)
Lemma bsim_820_02 : halts (TM_from_str "1RB1LE_1RC1LB_1LD0RG_1LF0LE_0LC0LB_0RC---_0RC1RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35864539). vm_cast_no_check (eq_refl (Some true)). Qed.
