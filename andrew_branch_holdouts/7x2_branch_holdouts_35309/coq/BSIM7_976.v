(* BSIM7_976.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 976) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199542766604 ops=1926142 p=12 *)
Lemma bsim_976_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC0LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199542766606 ops=1926142 p=12 *)
Lemma bsim_976_01 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC0LG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926158). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=199542766602 ops=1926142 p=12 *)
Lemma bsim_976_02 : halts (TM_from_str "1RB0RA_1LC0LE_0LD1LC_1RA1LB_1LF0RD_0LC1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1926158). vm_cast_no_check (eq_refl (Some true)). Qed.
