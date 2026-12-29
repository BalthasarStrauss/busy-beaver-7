(* BSIM7_500.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 500) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767249 ops=907440 p=12 *)
Lemma bsim_500_00 : halts (TM_from_str "1RB1RF_0RC0LG_1RD1RG_1LE1LD_1RA0LD_1RA0RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767249 ops=907440 p=12 *)
Lemma bsim_500_01 : halts (TM_from_str "1RB1RF_0RC0LG_1RD1RG_1LE1LD_1RA0LD_1RA0RE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767269 ops=907440 p=12 *)
Lemma bsim_500_02 : halts (TM_from_str "1RB1RF_0RC0LG_1RD1RG_1LE1LD_1RA0LD_1RA0RE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.
