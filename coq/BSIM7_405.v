(* BSIM7_405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=617694718112563 ops=77208251 p=12 *)
Lemma bsim_405_00 : halts (TM_from_str "1RB0RG_1LC1RF_1RD1LB_1RA0RE_0LB1RE_0RC0LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 77208267). vm_cast_no_check (eq_refl (Some true)). Qed.
