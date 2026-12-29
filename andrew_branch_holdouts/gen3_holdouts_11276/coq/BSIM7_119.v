(* BSIM7_119.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 119) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=12387669498 ops=498574 p=12 *)
Lemma bsim_119_00 : ~ halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RF") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=12387669504 ops=498574 p=12 *)
Lemma bsim_119_01 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1LG_---1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=12387669498 ops=498574 p=12 *)
Lemma bsim_119_02 : ~ halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 498590). vm_cast_no_check (eq_refl (Some false)). Qed.
