(* BSIM7_7660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33320127041882 ops=27139717 p=12 *)
Lemma bsim_7660_00 : halts (TM_from_str "1RB1LD_1LC0RC_0LG0LD_1RE0LB_0LF0RA_---1RA_0RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27139733). vm_cast_no_check (eq_refl (Some true)). Qed.
