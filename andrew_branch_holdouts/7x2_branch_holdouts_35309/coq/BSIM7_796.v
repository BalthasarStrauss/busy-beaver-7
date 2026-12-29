(* BSIM7_796.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 796) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92541560907 ops=1530484 p=12 *)
Lemma bsim_796_00 : halts (TM_from_str "1RB1RG_1RC0RB_1LD---_1LE1LD_1LF1LE_1RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1530500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92541560923 ops=1530484 p=12 *)
Lemma bsim_796_01 : halts (TM_from_str "1RB1RG_1RC0RB_1LD---_1RE1LD_1LF1LE_1RA0LE_1RG0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1530500). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=215468871205 ops=1538883 p=9 *)
Lemma bsim_796_02 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RF_1RC0LA_1LB0RF_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538899). vm_cast_no_check (eq_refl (Some true)). Qed.
