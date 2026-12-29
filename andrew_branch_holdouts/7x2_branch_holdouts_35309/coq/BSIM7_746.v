(* BSIM7_746.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 746) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125503991 ops=1507571 p=12 *)
Lemma bsim_746_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB1RG_0RA0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382901 ops=1507571 p=12 *)
Lemma bsim_746_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382903 ops=1507571 p=12 *)
Lemma bsim_746_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
