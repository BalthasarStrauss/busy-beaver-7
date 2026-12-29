(* BSIM7_12609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42108489545 ops=41256335 p=9 *)
Lemma bsim_12609_00 : halts (TM_from_str "1RB1RG_1RC1RF_1LD0LC_1RF1LE_1LA0LC_---1RE_1RA0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 41256351). vm_cast_no_check (eq_refl (Some true)). Qed.
