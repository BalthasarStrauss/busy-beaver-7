(* BSIM7_9715.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95483357933022 ops=40070990 p=12 *)
Lemma bsim_9715_00 : halts (TM_from_str "1RB1RB_0RC1RB_1RD0RG_1RE0RA_1LF0LE_1LA1LE_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40071006). vm_cast_no_check (eq_refl (Some true)). Qed.
