(* BSIM7_13372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72485011507 ops=28739033 p=6 *)
Lemma bsim_13372_00 : halts (TM_from_str "1RB1LG_1RC0RB_0LD0LC_1RE1RE_1RF1RA_1LA0RE_---1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28739049). vm_cast_no_check (eq_refl (Some true)). Qed.
