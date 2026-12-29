(* BSIM7_11567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586325466714 ops=30943983 p=12 *)
Lemma bsim_11567_00 : halts (TM_from_str "1RB0RC_1LA0LD_0RF1RD_1LE1RA_0LC0LE_1RG---_1RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943999). vm_cast_no_check (eq_refl (Some true)). Qed.
