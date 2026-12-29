(* BSIM7_13954.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13954) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36573037640 ops=23215704 p=12 *)
Lemma bsim_13954_00 : halts (TM_from_str "1RB1LD_0RC1LE_1RD1RB_1LA0RB_0LG0LF_1LC1RE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23215720). vm_cast_no_check (eq_refl (Some true)). Qed.
