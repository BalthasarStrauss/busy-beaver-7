(* BSIM7_209.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387771092 ops=490561 p=12 *)
Lemma bsim_209_00 : halts (TM_from_str "1RB0LF_0RC0RA_1RD0LA_1LE0LG_1LF0LE_1RG0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15484624979 ops=490561 p=12 *)
Lemma bsim_209_01 : halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LE0LF_1RF0LE_0LG1RA_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387771091 ops=490561 p=12 *)
Lemma bsim_209_02 : halts (TM_from_str "1RB0LG_0RC0RA_1RD0LA_1LE0LG_1LF0LE_1RG0LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 490577). vm_cast_no_check (eq_refl (Some true)). Qed.
