(* BSIM7_16913.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16913) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18907619264189 ops=21297318 p=7 *)
Lemma bsim_16913_00 : halts (TM_from_str "1RB0LE_1RC1RC_1LD0RC_1LG1LA_1LF0LG_1LG---_0LB1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21297334). vm_cast_no_check (eq_refl (Some true)). Qed.
