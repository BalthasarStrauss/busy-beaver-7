(* BSIM7_402.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20269705220 ops=725391 p=12 *)
Lemma bsim_402_00 : halts (TM_from_str "1RB---_1LC0RA_1LE1LD_0LC0LD_0RF0LF_1LD1RG_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725407). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27025698392 ops=725391 p=12 *)
Lemma bsim_402_01 : halts (TM_from_str "1RB---_1LC0RA_1LE1LD_0LC0LD_0RF1RE_1LD1RG_1LE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725407). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269405102 ops=725391 p=12 *)
Lemma bsim_402_02 : halts (TM_from_str "1RB---_1LC0RA_1LE1LD_0LC0LD_0RF1RE_1LD1RG_1RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 725407). vm_cast_no_check (eq_refl (Some true)). Qed.
