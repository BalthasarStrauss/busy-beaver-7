(* BSIM7_1089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142215886876900 ops=20760785 p=12 *)
Lemma bsim_1089_00 : halts (TM_from_str "1RB1RA_0RC1RD_0LD1RC_1LE0RG_---0LF_0RG1LG_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
