(* BSIM7_14694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57296801150 ops=24253270 p=12 *)
Lemma bsim_14694_00 : halts (TM_from_str "1RB1RG_0RC1RA_1LD0RD_1LE0LF_1RD1LC_0LC0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24253286). vm_cast_no_check (eq_refl (Some true)). Qed.
