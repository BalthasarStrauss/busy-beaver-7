(* BSIM7_7477.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7477) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49529141845464 ops=22945930 p=10 *)
Lemma bsim_7477_00 : halts (TM_from_str "1RB---_0RC1LE_1RD0RF_1LE0RG_0LG1LB_0RA1RC_0LB0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22945946). vm_cast_no_check (eq_refl (Some true)). Qed.
