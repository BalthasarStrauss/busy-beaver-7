(* BSIM7_7667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67965801817 ops=27279367 p=12 *)
Lemma bsim_7667_00 : halts (TM_from_str "1RB1LG_1LC1LG_1RD1LB_---1RE_1RG1RF_0RD0RA_0LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27279383). vm_cast_no_check (eq_refl (Some true)). Qed.
