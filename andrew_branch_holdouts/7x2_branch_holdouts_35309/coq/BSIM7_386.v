(* BSIM7_386.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 386) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_386_00 : halts (TM_from_str "1RB---_1LC0RE_0LF0LD_1RA0LA_1RF0RE_1LG0RB_1RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_386_01 : halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0LA_1RB1LC_1RG0RF_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269705224 ops=706060 p=12 *)
Lemma bsim_386_02 : halts (TM_from_str "1RB---_1LC0RF_0LG0LD_1RE0LA_1RF1LC_1RG0RF_1LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706076). vm_cast_no_check (eq_refl (Some true)). Qed.
