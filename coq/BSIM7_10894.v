(* BSIM7_10894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317509941481494 ops=45920848 p=12 *)
Lemma bsim_10894_00 : halts (TM_from_str "1RB0RC_1LC1RA_1RA1RD_0RG0LE_1RC1LF_0RB0LD_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45920864). vm_cast_no_check (eq_refl (Some true)). Qed.
