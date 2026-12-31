(* BSIM7_17319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25975833707076 ops=21008344 p=12 *)
Lemma bsim_17319_00 : halts (TM_from_str "1RB1LC_1RC1RB_0LD0LG_1LE1RE_1LF---_0LA1LF_0LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21008360). vm_cast_no_check (eq_refl (Some true)). Qed.
