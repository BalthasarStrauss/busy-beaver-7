(* BSIM7_747.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382905 ops=1507571 p=12 *)
Lemma bsim_747_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153906519647 ops=1507571 p=12 *)
Lemma bsim_747_01 : halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LE0LD_0RA0RF_1RG0LA_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153905398561 ops=1507571 p=12 *)
Lemma bsim_747_02 : halts (TM_from_str "1RB0LF_1LC1RE_---0LD_1LE0LD_0RA0RF_1RG0LA_0RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
