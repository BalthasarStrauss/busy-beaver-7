(* BSIM7_519.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195201910 ops=26164531 p=12 *)
Lemma bsim_519_00 : halts (TM_from_str "1RB0RB_1LC0LE_1RD0LB_0LE0RA_1RF1LD_0RG---_1RE0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54175820843 ops=26164531 p=12 *)
Lemma bsim_519_01 : halts (TM_from_str "1RB0RD_1LC1RA_0LF1LD_1LE1LC_1RB---_1RG1LA_0RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164547). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54169435178 ops=26164533 p=12 *)
Lemma bsim_519_02 : halts (TM_from_str "1RB0LC_1LC1RA_1RF1RD_0LE1LD_0RB1LA_0RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164549). vm_cast_no_check (eq_refl (Some true)). Qed.
