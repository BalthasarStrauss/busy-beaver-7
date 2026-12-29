(* BSIM7_116.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387669504 ops=498574 p=12 *)
Lemma bsim_116_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_0LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669503 ops=498574 p=12 *)
Lemma bsim_116_01 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_0RG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387669504 ops=498574 p=12 *)
Lemma bsim_116_02 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA0RG_1LG---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.
