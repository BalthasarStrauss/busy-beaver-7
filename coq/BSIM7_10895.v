(* BSIM7_10895.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10895) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=317509941481475 ops=45920848 p=12 *)
Lemma bsim_10895_00 : halts (TM_from_str "1RB1LC_1LC1LD_1LA0LB_0LG0RE_1LB1RF_0LA0RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45920864). vm_cast_no_check (eq_refl (Some true)). Qed.
