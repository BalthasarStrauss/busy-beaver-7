(* BSIM7_14068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16126082947764 ops=22878642 p=9 *)
Lemma bsim_14068_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LC0RA_1LE0LF_0LA0LE_1LG1RF_---1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22878658). vm_cast_no_check (eq_refl (Some true)). Qed.
