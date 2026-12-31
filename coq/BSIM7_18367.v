(* BSIM7_18367.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18367) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33659627797643 ops=22944209 p=12 *)
Lemma bsim_18367_00 : halts (TM_from_str "1RB---_1RC1RG_0RD1RA_1LE0RE_0LF0LE_1RA1LE_1RC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22944225). vm_cast_no_check (eq_refl (Some true)). Qed.
