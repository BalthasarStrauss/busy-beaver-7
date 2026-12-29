(* BSIM7_494.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767249 ops=907439 p=12 *)
Lemma bsim_494_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0LG_1LE1LD_1RA0LD_1RA0RE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32317146245 ops=907439 p=12 *)
Lemma bsim_494_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_0LG0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767249 ops=907439 p=12 *)
Lemma bsim_494_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1LG_1LE1LD_1RA0LD_1RA0RE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.
