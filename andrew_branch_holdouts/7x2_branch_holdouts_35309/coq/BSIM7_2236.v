(* BSIM7_2236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20337676481 ops=11537105 p=10 *)
Lemma bsim_2236_00 : halts (TM_from_str "1RB0LD_1RC1RA_1RD0RC_0RE1LA_0LF0RG_1LD---_1LB1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 11537121). vm_cast_no_check (eq_refl (Some true)). Qed.
