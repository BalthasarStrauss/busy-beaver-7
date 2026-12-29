(* BSIM7_487.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50707409020 ops=865166 p=12 *)
Lemma bsim_487_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0RB_1RE0LD_0RF1LE_1RG0LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 865182). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777463 ops=865337 p=12 *)
Lemma bsim_487_01 : halts (TM_from_str "1RB0RF_1LC0RB_---1LD_0LE0LG_0RF0LA_1RA1LF_1LD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 865353). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30545777462 ops=865337 p=12 *)
Lemma bsim_487_02 : halts (TM_from_str "1RB0RF_1LC0RC_---1LD_0LE0LG_0RF0LA_1RA1LF_1LD0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 865353). vm_cast_no_check (eq_refl (Some true)). Qed.
