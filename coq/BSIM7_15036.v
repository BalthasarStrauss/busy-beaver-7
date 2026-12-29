(* BSIM7_15036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19318472602826 ops=22199136 p=12 *)
Lemma bsim_15036_00 : halts (TM_from_str "1RB1RG_1RC0LF_1RD1RG_0RE1RC_0LF---_1LB1LF_1RA0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22199152). vm_cast_no_check (eq_refl (Some true)). Qed.
