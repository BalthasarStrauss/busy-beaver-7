(* BSIM7_756.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382913 ops=1507573 p=12 *)
Lemma bsim_756_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382913 ops=1507573 p=12 *)
Lemma bsim_756_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123125504001 ops=1507573 p=12 *)
Lemma bsim_756_02 : halts (TM_from_str "1RB0LD_1LC1RG_0LD0LC_1RE1RB_0LF1RF_---1RG_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.
