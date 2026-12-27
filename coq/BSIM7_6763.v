(* BSIM7_6763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119155156808728 ops=34414389 p=12 *)
Lemma bsim_6763_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0RG_1LF---_1LG0RA_1RG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34414405). vm_cast_no_check (eq_refl (Some true)). Qed.
