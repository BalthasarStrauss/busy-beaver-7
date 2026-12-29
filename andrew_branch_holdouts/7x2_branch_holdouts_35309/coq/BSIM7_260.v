(* BSIM7_260.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17023116474 ops=535573 p=8 *)
Lemma bsim_260_00 : halts (TM_from_str "1RB---_1LC1LD_0LD0RC_1RE0LB_0RF0LC_1LC1RG_1RF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023116474 ops=535573 p=8 *)
Lemma bsim_260_01 : halts (TM_from_str "1RB---_1LC1LD_0LD0RC_1RE0LB_0RF0LC_1LC1RG_1RF1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931702 ops=535573 p=8 *)
Lemma bsim_260_02 : halts (TM_from_str "1RB---_1LC1LD_0LD0RC_1RE0LB_0RF0RB_1LC1RG_1RF0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 535589). vm_cast_no_check (eq_refl (Some true)). Qed.
