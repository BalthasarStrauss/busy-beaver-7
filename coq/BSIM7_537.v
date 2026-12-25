(* BSIM7_537.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 537) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68871646279 ops=28066152 p=12 *)
Lemma bsim_537_00 : halts (TM_from_str "1RB0RF_0LC1LB_1LF1LD_1RE0RB_0RB1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68871635535 ops=28066152 p=12 *)
Lemma bsim_537_01 : halts (TM_from_str "1RB1LB_0LC1LB_1LG1LD_1RE0RB_1LF1RD_---0RG_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=68871639081 ops=28066152 p=12 *)
Lemma bsim_537_02 : halts (TM_from_str "1RB1RB_0LC1LB_1LF1LD_1RE0RB_0RB1RD_1RG1LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28066168). vm_cast_no_check (eq_refl (Some true)). Qed.
