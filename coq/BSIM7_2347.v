(* BSIM7_2347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63375972604 ops=32681376 p=12 *)
Lemma bsim_2347_00 : halts (TM_from_str "1RB1RG_1RC1RE_1LD1LA_---0LC_1LF0RB_1RG1LE_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32681392). vm_cast_no_check (eq_refl (Some true)). Qed.
