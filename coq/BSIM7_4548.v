(* BSIM7_4548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39150505417842 ops=24757438 p=4 *)
Lemma bsim_4548_00 : halts (TM_from_str "1RB1RA_1LC1LE_---1LD_0RB0LF_1RE0RA_0LG1LB_1RB1LE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24757454). vm_cast_no_check (eq_refl (Some true)). Qed.
