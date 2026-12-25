(* BSIM7_205.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 205) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180027731603380 ops=76686186 p=12 *)
Lemma bsim_205_00 : halts (TM_from_str "1RB1RG_0LC0RB_1RA1LD_1RE1LF_---0LD_0LG1LC_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 76686202). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1992210800589453 ops=93279319 p=12 *)
Lemma bsim_205_01 : halts (TM_from_str "1RB1LC_0RC1RD_1LD1RF_1LE0RD_1RA0LE_---1RG_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 93279335). vm_cast_no_check (eq_refl (Some true)). Qed.
