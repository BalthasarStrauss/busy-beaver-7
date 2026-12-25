(* BSIM7_595.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=194727171344 ops=56389422 p=12 *)
Lemma bsim_595_00 : halts (TM_from_str "1RB1RE_1LC0LD_0RD0LB_---0RE_1LF0LG_1RG1LE_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56389438). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727160778 ops=56389463 p=12 *)
Lemma bsim_595_01 : halts (TM_from_str "1RB1LE_1LC1LG_1RD0LB_1RB1RE_1LA0LF_0RD1RF_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56389479). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=194727347238 ops=56391061 p=12 *)
Lemma bsim_595_02 : halts (TM_from_str "1RB1LF_0RC1RB_1RD1RF_1LE0LG_1LA0LD_1LA0LB_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 56391077). vm_cast_no_check (eq_refl (Some true)). Qed.
