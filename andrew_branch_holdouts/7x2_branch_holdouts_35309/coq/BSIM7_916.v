(* BSIM7_916.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92340964906 ops=1552909 p=12 *)
Lemma bsim_916_00 : halts (TM_from_str "1RB---_0RC1RG_0LD1LA_1LE1LC_0LF0RF_1RG1LD_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1552925). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92340324298 ops=1552909 p=12 *)
Lemma bsim_916_01 : halts (TM_from_str "1RB---_0RC1RG_0LD1LA_1LE1LC_0LF1LE_1RG1LD_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1552925). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123123421970 ops=1552916 p=12 *)
Lemma bsim_916_02 : halts (TM_from_str "1RB0RA_0RC0LE_0LD0LG_1LE1LC_0LF0RF_1RA1LD_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1552932). vm_cast_no_check (eq_refl (Some true)). Qed.
