(* BSIM7_5858.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5858) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187880133921 ops=36418926 p=4 *)
Lemma bsim_5858_00 : halts (TM_from_str "1RB1RE_0RC0RA_1LD1RC_0LE0RD_0LG0RF_1LA---_1LA0RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 36418942). vm_cast_no_check (eq_refl (Some true)). Qed.
