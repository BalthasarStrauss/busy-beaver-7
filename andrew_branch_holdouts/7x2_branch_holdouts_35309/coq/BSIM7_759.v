(* BSIM7_759.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123124382927 ops=1507574 p=12 *)
Lemma bsim_759_00 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_0RA0RD_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382946 ops=1507574 p=12 *)
Lemma bsim_759_01 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_0RA0RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124382946 ops=1507574 p=12 *)
Lemma bsim_759_02 : halts (TM_from_str "1RB0LD_1LC1RF_0LD0LC_1RE1RB_0RA0RG_0RA0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.
