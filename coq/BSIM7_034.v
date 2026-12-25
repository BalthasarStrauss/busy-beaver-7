(* BSIM7_034.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 34) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31714748460683 ops=36865690 p=12 *)
Lemma bsim_034_00 : halts (TM_from_str "1RB0RD_0LC0RF_0LG1LD_1RE1LD_---1RF_1RA0RG_1RB1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27184179656437 ops=36865690 p=12 *)
Lemma bsim_034_01 : halts (TM_from_str "1RB0RD_0LC0RF_1LC1LD_1RE1LD_---1RF_1RA0RG_1RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36865706). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=144678341182593 ops=37198208 p=7 *)
Lemma bsim_034_02 : halts (TM_from_str "1RB---_1LC0LB_1RD1LB_0RA0RE_0RG0RF_0LD1RC_0LF1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 37198224). vm_cast_no_check (eq_refl (Some true)). Qed.
