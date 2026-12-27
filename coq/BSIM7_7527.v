(* BSIM7_7527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102370792586 ops=23619752 p=12 *)
Lemma bsim_7527_00 : halts (TM_from_str "1RB0RE_0RC0LC_0LD1RF_1LE1LA_1RC1LC_1RA0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23619768). vm_cast_no_check (eq_refl (Some true)). Qed.
