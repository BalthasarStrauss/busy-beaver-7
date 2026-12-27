(* BSIM7_9371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7955036095501 ops=42101645 p=11 *)
Lemma bsim_9371_00 : halts (TM_from_str "1RB0RA_0RC0LG_1RD1LD_1LE1LG_1RA1LF_0LD---_0LD1LC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 42101661). vm_cast_no_check (eq_refl (Some true)). Qed.
