(* BSIM7_14277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23607622632514 ops=24775666 p=12 *)
Lemma bsim_14277_00 : halts (TM_from_str "1RB1LG_0LC0RE_0LD1LC_1RE0LC_1RF1LA_1RA0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24775682). vm_cast_no_check (eq_refl (Some true)). Qed.
