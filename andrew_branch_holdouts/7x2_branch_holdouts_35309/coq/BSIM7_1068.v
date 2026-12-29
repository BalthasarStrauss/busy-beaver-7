(* BSIM7_1068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148644423013 ops=2166841 p=12 *)
Lemma bsim_1068_00 : halts (TM_from_str "1RB1LE_1RC0RB_0LD0RB_---1LE_0LG0LF_1LE1RD_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2166857). vm_cast_no_check (eq_refl (Some true)). Qed.
