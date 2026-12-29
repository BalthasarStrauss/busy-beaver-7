(* BSIM7_130.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 130) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11166269325 ops=460096 p=12 *)
Lemma bsim_130_00 : halts (TM_from_str "1RB---_1LC1RB_1RE1LD_0LC0LD_0RF1RE_1LD1RG_1LE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 460112). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448407 ops=463459 p=12 *)
Lemma bsim_130_01 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10759448407 ops=463459 p=12 *)
Lemma bsim_130_02 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0RG_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 463475). vm_cast_no_check (eq_refl (Some true)). Qed.
