(* BSIM7_337.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23571438726 ops=668691 p=12 *)
Lemma bsim_337_00 : halts (TM_from_str "1RB1LF_1LC1RE_1RF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668707). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17678649124 ops=668691 p=12 *)
Lemma bsim_337_01 : halts (TM_from_str "1RB1RF_1LC1RE_1LF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668707). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23571438728 ops=668691 p=12 *)
Lemma bsim_337_02 : halts (TM_from_str "1RB1RF_1LC1RE_1RF0LD_1LA---_0RB0RE_0LG1LF_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 668707). vm_cast_no_check (eq_refl (Some true)). Qed.
