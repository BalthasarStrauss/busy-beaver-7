(* BSIM7_4348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082517522427 ops=31235148 p=12 *)
Lemma bsim_4348_00 : halts (TM_from_str "1RB0LC_1RC1RG_1LD1RE_1LE0LD_1RF0RA_0RC0LC_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31235164). vm_cast_no_check (eq_refl (Some true)). Qed.
