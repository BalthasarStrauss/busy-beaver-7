(* BSIM7_10756.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10756) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257288017888951 ops=45106477 p=12 *)
Lemma bsim_10756_00 : halts (TM_from_str "1RB1RG_1LB0RC_1RA1RD_1LE0RF_0LC0LE_0RE---_0LG0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45106493). vm_cast_no_check (eq_refl (Some true)). Qed.
