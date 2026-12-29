(* BSIM7_273.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_273_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_273_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767251 ops=907440 p=12 *)
Lemma bsim_273_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.
