(* BSIM7_271.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 271) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767252 ops=907440 p=12 *)
Lemma bsim_271_00 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767250 ops=907440 p=12 *)
Lemma bsim_271_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32316767252 ops=907440 p=12 *)
Lemma bsim_271_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_1RA0RE_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.
