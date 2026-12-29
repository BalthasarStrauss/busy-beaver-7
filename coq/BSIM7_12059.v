(* BSIM7_12059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61204617988857 ops=36170336 p=12 *)
Lemma bsim_12059_00 : halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_1RE0RG_1LF1RC_1RA1LE_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36170352). vm_cast_no_check (eq_refl (Some true)). Qed.
