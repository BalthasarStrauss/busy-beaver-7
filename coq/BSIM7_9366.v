(* BSIM7_9366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76359400192755 ops=42067559 p=12 *)
Lemma bsim_9366_00 : halts (TM_from_str "1RB0RG_0RC0LB_1LD1RC_1LB0RE_1RA1RF_1RD0RC_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42067575). vm_cast_no_check (eq_refl (Some true)). Qed.
