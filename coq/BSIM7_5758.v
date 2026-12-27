(* BSIM7_5758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29457776635638 ops=24814351 p=12 *)
Lemma bsim_5758_00 : halts (TM_from_str "1RB0RC_0RC0LE_1RD1RA_0RE1RG_1LF0RC_0LB1LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24814367). vm_cast_no_check (eq_refl (Some true)). Qed.
