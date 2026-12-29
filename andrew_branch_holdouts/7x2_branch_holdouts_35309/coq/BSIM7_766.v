(* BSIM7_766.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382931 ops=1507576 p=12 *)
Lemma bsim_766_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_0RA0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507592). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=380300583632 ops=1509590 p=12 *)
Lemma bsim_766_01 : halts (TM_from_str "1RB1RC_0RC0RF_1LD0LD_1RE1LD_1RF1LC_1RA0LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1509606). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92339843832 ops=1512869 p=12 *)
Lemma bsim_766_02 : halts (TM_from_str "1RB---_1LC1RE_0LD1LC_1RE1LF_0RB0RE_1LC1LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512885). vm_cast_no_check (eq_refl (Some true)). Qed.
