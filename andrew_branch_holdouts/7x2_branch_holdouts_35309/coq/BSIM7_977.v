(* BSIM7_977.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199542766600 ops=1926142 p=12 *)
Lemma bsim_977_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199542766641 ops=1926145 p=12 *)
Lemma bsim_977_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926161). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=149650359680 ops=1927404 p=12 *)
Lemma bsim_977_02 : halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA---_1LA1LE_1RF0RA_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1927420). vm_cast_no_check (eq_refl (Some true)). Qed.
