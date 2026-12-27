(* BSIM7_6327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142209529225 ops=31394595 p=12 *)
Lemma bsim_6327_00 : halts (TM_from_str "1RB0RG_1LC1RE_0LD1LC_0RA1LF_1RA0RC_---1LE_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31394611). vm_cast_no_check (eq_refl (Some true)). Qed.
