(* BSIM7_323.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171383731271 ops=59172686 p=12 *)
Lemma bsim_323_00 : halts (TM_from_str "1RB1LE_0RC0RA_1LD1RG_0LE1RA_0RF0LF_1RF1LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59172702). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=201720479234 ops=59573457 p=12 *)
Lemma bsim_323_01 : halts (TM_from_str "1RB1LC_1LB0RA_0LD1RB_1LE1RD_1RF1RG_0LC1RE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 59573473). vm_cast_no_check (eq_refl (Some true)). Qed.
