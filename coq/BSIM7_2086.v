(* BSIM7_2086.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2086) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24392695913635 ops=29850315 p=12 *)
Lemma bsim_2086_00 : halts (TM_from_str "1RB1RF_1LC0RE_1LD0LB_1RE0RC_1LB1RA_1RA1RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850331). vm_cast_no_check (eq_refl (Some true)). Qed.
