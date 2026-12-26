(* BSIM7_1556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46210429257286 ops=22587662 p=9 *)
Lemma bsim_1556_00 : halts (TM_from_str "1RB0RF_1LC0LG_1RF0LD_1LE---_0LB0RC_1LA0RA_0LF1RC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22587678). vm_cast_no_check (eq_refl (Some true)). Qed.
