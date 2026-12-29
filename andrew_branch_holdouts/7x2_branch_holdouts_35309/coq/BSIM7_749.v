(* BSIM7_749.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 749) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123125984450 ops=1507571 p=12 *)
Lemma bsim_749_00 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LA0LB_0RA0RF_1RE0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123124863374 ops=1507571 p=12 *)
Lemma bsim_749_01 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LA0RA_0RA0RF_1RE0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184685613422 ops=1507571 p=12 *)
Lemma bsim_749_02 : halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_0LA0RA_1LD0RF_1RE0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507587). vm_cast_no_check (eq_refl (Some true)). Qed.
