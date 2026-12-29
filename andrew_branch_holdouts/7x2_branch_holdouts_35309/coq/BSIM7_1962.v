(* BSIM7_1962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407534729272 ops=7911001 p=12 *)
Lemma bsim_1962_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1RE1RC_0LB1LE_1LE1LG_1RD1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7911017). vm_cast_no_check (eq_refl (Some true)). Qed.
