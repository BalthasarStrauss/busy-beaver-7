(* BSIM7_755.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382915 ops=1507573 p=12 *)
Lemma bsim_755_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382915 ops=1507573 p=12 *)
Lemma bsim_755_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382913 ops=1507573 p=12 *)
Lemma bsim_755_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA1RG_0RA0RD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507589). vm_cast_no_check (eq_refl (Some true)). Qed.
