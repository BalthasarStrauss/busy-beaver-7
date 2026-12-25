(* BSIM7_127.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125100105225690 ops=57320814 p=12 *)
Lemma bsim_127_00 : halts (TM_from_str "1RB1RD_1LC1RE_1RD1LB_0RA1LE_0RF0LC_1RG0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 57320830). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=296079825978 ops=86371172 p=12 *)
Lemma bsim_127_01 : halts (TM_from_str "1RB1RA_1LC0RD_0LE0LD_1LE0LF_1RA0RB_1LG0LE_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371188). vm_cast_no_check (eq_refl (Some true)). Qed.
