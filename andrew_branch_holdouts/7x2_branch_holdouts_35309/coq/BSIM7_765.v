(* BSIM7_765.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153904597787 ops=1507574 p=12 *)
Lemma bsim_765_00 : halts (TM_from_str "1RB1LD_1LC1RF_1LD0LC_1RE0LC_---0RA_1LE0RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92344968817 ops=1507574 p=12 *)
Lemma bsim_765_01 : halts (TM_from_str "1RB1LD_1LC1RG_1LD0LC_0RE0LC_---0LF_1RG0RD_0RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125504021 ops=1507576 p=12 *)
Lemma bsim_765_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0LB0RG_0RA0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507592). vm_cast_no_check (eq_refl (Some true)). Qed.
