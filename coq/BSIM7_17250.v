(* BSIM7_17250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88478320215 ops=23413258 p=12 *)
Lemma bsim_17250_00 : halts (TM_from_str "1RB1RE_0LC1LB_1LE0RD_1RC1RG_1RA0LF_1LD0RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23413274). vm_cast_no_check (eq_refl (Some true)). Qed.
