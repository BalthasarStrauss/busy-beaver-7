(* BSIM7_272.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 272) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767252 ops=907440 p=12 *)
Lemma bsim_272_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_272_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=32316767248 ops=907440 p=12 *)
Lemma bsim_272_02 : ~ halts (TM_from_str "1RB1RF_0RC0LF_1RD1RG_1LE1LD_1RA0LD_1RA0RE_0LC---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some false)). Qed.
