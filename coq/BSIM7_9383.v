(* BSIM7_9383.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9383) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737740016236 ops=42142751 p=12 *)
Lemma bsim_9383_00 : halts (TM_from_str "1RB0LB_0LC0RA_1RD1LB_0LE0RC_1RG1RF_0RE---_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42142767). vm_cast_no_check (eq_refl (Some true)). Qed.
