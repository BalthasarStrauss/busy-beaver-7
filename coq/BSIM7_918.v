(* BSIM7_918.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126079306827 ops=22878642 p=9 *)
Lemma bsim_918_00 : halts (TM_from_str "1RB0LE_0RC1RA_1LC0RD_1RB0LE_1LF1LG_0LD0LF_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27109838198 ops=22913233 p=12 *)
Lemma bsim_918_01 : halts (TM_from_str "1RB1RC_1LA1RF_1LD0RC_1LE0LG_1LA0LD_---1RE_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22913249). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26054689090726 ops=23025853 p=12 *)
Lemma bsim_918_02 : halts (TM_from_str "1RB1LD_0LC0LB_1RE1RD_1LB---_0RF1RC_1RG0LC_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23025869). vm_cast_no_check (eq_refl (Some true)). Qed.
