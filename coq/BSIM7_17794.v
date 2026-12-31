(* BSIM7_17794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56489652016622 ops=20796125 p=12 *)
Lemma bsim_17794_00 : halts (TM_from_str "1RB0RA_0RC1RA_1RD1LD_1LE---_1LF0RC_1LG0LE_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20796141). vm_cast_no_check (eq_refl (Some true)). Qed.
