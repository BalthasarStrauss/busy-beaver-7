(* BSIM7_983.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48139501864153 ops=31308819 p=6 *)
Lemma bsim_983_00 : halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_0LE1RF_1RA0LC_1RG0LA_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31308835). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=106894806213720 ops=31431120 p=10 *)
Lemma bsim_983_01 : halts (TM_from_str "1RB1LD_0LC0RF_1RA0LD_1LE1LB_1LB1LG_1LE0RF_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27487864877008 ops=31485225 p=12 *)
Lemma bsim_983_02 : halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE1RA_1LC0RF_1RG0LC_0RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31485241). vm_cast_no_check (eq_refl (Some true)). Qed.
