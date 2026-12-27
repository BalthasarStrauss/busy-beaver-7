(* BSIM7_4295.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4295) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11728140810112 ops=23666355 p=12 *)
Lemma bsim_4295_00 : halts (TM_from_str "1RB1RC_0LA---_1RD0RC_1LE1RC_1LF1RE_0LG0LE_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23666371). vm_cast_no_check (eq_refl (Some true)). Qed.
