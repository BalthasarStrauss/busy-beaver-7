(* BSIM7_14078.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14078) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103531156752 ops=23543523 p=12 *)
Lemma bsim_14078_00 : halts (TM_from_str "1RB1RA_1LC1RF_1LG1LD_1LE0LC_1LA0RC_1LE0RB_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23543539). vm_cast_no_check (eq_refl (Some true)). Qed.
