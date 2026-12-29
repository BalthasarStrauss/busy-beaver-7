(* BSIM7_11510.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11510) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48783385205 ops=23227628 p=12 *)
Lemma bsim_11510_00 : halts (TM_from_str "1RB1RC_0LA0RD_1LD1RF_0LG1RE_---1LC_0RC1LG_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23227644). vm_cast_no_check (eq_refl (Some true)). Qed.
