(* BSIM7_1385.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1385) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=607660294321 ops=23218470 p=8 *)
Lemma bsim_1385_00 : halts (TM_from_str "1RB0RC_1RC1RG_1RD0LB_1LE0RC_1LA0LF_0LE0RF_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23218486). vm_cast_no_check (eq_refl (Some true)). Qed.
