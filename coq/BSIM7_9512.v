(* BSIM7_9512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123712234415712 ops=42598115 p=12 *)
Lemma bsim_9512_00 : halts (TM_from_str "1RB1RG_0RC---_1LC1RD_1RF0LE_0RA1RF_1LG0RE_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42598131). vm_cast_no_check (eq_refl (Some true)). Qed.
