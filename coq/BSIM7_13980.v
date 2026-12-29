(* BSIM7_13980.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13980) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36567249828 ops=23215704 p=12 *)
Lemma bsim_13980_00 : halts (TM_from_str "1RB1LD_0RC1LE_1RD1RB_1LA0RB_1LG0LF_1LC1RB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23215720). vm_cast_no_check (eq_refl (Some true)). Qed.
