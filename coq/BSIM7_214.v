(* BSIM7_214.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36219923178 ops=27809523 p=12 *)
Lemma bsim_214_00 : halts (TM_from_str "1RB1RD_0LC1RA_1RB1LC_0RB0LE_1RF1LD_1RG1RD_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27809539). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=102944561630974 ops=37616776 p=12 *)
Lemma bsim_214_01 : halts (TM_from_str "1RB0RC_0LA0RB_0RD---_0RE1RF_1RF0LG_1LE1RA_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37616792). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=80551171255 ops=39955219 p=12 *)
Lemma bsim_214_02 : halts (TM_from_str "1RB0RG_1RC0RE_1RD1RG_1RE0LD_1LF1RG_---1LD_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39955235). vm_cast_no_check (eq_refl (Some true)). Qed.
