(* BSIM7_697.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 697) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903476685 ops=1507563 p=12 *)
Lemma bsim_697_00 : halts (TM_from_str "1RB0RC_1LA0LE_---0LD_0RE0RD_1LF1LG_1LA1LC_1RD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902836071 ops=1507563 p=12 *)
Lemma bsim_697_01 : halts (TM_from_str "1RB0RC_1LA0LE_---1LD_1LA1LC_1LD1LF_1RG1LB_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903957161 ops=1507563 p=12 *)
Lemma bsim_697_02 : halts (TM_from_str "1RB0RC_1LA0LF_---1LD_0RE1LC_1RG1LB_1LD1LE_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
