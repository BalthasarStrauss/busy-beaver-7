(* BSIM7_798.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=184687375085 ops=1538883 p=9 *)
Lemma bsim_798_00 : halts (TM_from_str "1RB1LF_0LC1LG_0RE1LD_1LE1RG_1RF0LA_1LB0RF_---0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538899). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184687375233 ops=1538887 p=9 *)
Lemma bsim_798_01 : halts (TM_from_str "1RB0LG_0LC---_0RE1LD_1LE1RF_1RF0LA_1LB0RF_1RD0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538903). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153909242328 ops=1538893 p=9 *)
Lemma bsim_798_02 : halts (TM_from_str "1RB0RG_0LC0LA_1LF0RD_1RE1RA_1RC1LF_1RG0LF_0RB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 1538909). vm_cast_no_check (eq_refl (Some true)). Qed.
