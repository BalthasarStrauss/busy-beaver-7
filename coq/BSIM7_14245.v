(* BSIM7_14245.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14245) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23231935730 ops=22319222 p=10 *)
Lemma bsim_14245_00 : halts (TM_from_str "1RB0LE_0LC0RC_1RF1RD_0LA---_1RF1LG_1RA0LB_1LD1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22319238). vm_cast_no_check (eq_refl (Some true)). Qed.
