(* BSIM7_003.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16194522043 ops=340827 p=12 *)
Lemma bsim_003_00 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1LE0LA_1RF1RB_1RG1RF_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 340843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16194522043 ops=340827 p=12 *)
Lemma bsim_003_01 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1LE0RA_1RF1RB_1RG1RF_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 340843). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16194522043 ops=340827 p=12 *)
Lemma bsim_003_02 : halts (TM_from_str "1RB---_1LC0LF_1LD0LB_1LE1LA_1RF1RB_1RG1RF_0LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 340843). vm_cast_no_check (eq_refl (Some true)). Qed.
