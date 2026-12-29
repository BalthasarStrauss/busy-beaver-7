(* BSIM7_497.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32316767250 ops=907439 p=12 *)
Lemma bsim_497_00 : halts (TM_from_str "1RB1RG_0RC0LG_1RD1LC_1LE---_1RA0LF_1LE1LF_1RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907455). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32317146246 ops=907440 p=12 *)
Lemma bsim_497_01 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RF_1LE1LD_1RA0LD_0LG0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=32317146245 ops=907440 p=12 *)
Lemma bsim_497_02 : halts (TM_from_str "1RB1RF_0RC0LF_1RD0RG_1LE1LD_1RA0LD_0LG0RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 907456). vm_cast_no_check (eq_refl (Some true)). Qed.
