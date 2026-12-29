(* BSIM7_006.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31378089126 ops=452792 p=12 *)
Lemma bsim_006_00 : halts (TM_from_str "1RB1LD_0RC0RG_1LC1RD_1RE1LD_1RF0LE_0RA0RF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 452808). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15306873927 ops=457581 p=12 *)
Lemma bsim_006_01 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15306873914 ops=457581 p=12 *)
Lemma bsim_006_02 : halts (TM_from_str "1RB1LF_1LC0RE_0LD0LB_0RA0LB_0RD1RG_1LA---_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 457597). vm_cast_no_check (eq_refl (Some true)). Qed.
