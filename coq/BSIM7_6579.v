(* BSIM7_6579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85951363437494 ops=32315334 p=10 *)
Lemma bsim_6579_00 : halts (TM_from_str "1RB0RC_1LB1RA_1LD1RG_0LE0LD_1RF1LD_0LB---_1RE1LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32315350). vm_cast_no_check (eq_refl (Some true)). Qed.
