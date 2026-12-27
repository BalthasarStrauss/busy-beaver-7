(* BSIM7_3399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3907582528288 ops=38946016 p=8 *)
Lemma bsim_3399_00 : halts (TM_from_str "1RB0RE_0RC0RF_0RD1RC_1LE1RB_0LF---_1LG0RE_0LA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38946032). vm_cast_no_check (eq_refl (Some true)). Qed.
