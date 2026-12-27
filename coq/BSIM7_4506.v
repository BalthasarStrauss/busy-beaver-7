(* BSIM7_4506.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4506) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17303130413954 ops=20105083 p=12 *)
Lemma bsim_4506_00 : halts (TM_from_str "1RB0RB_1LC1LG_1RE0LD_1LB0LF_---1RA_1LC0RD_0RE1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20105099). vm_cast_no_check (eq_refl (Some true)). Qed.
