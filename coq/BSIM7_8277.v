(* BSIM7_8277.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198239 ops=38889312 p=12 *)
Lemma bsim_8277_00 : halts (TM_from_str "1RB0LE_1LB0RC_1LE1RD_0RC0RD_1LF0RG_1LA1LE_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38889328). vm_cast_no_check (eq_refl (Some true)). Qed.
