(* BSIM7_13015.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13015) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26656108752887 ops=27213922 p=12 *)
Lemma bsim_13015_00 : halts (TM_from_str "1RB0LD_1RC---_1RD0RC_1LE0RE_0LG0LF_1RC0LD_0RB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27213938). vm_cast_no_check (eq_refl (Some true)). Qed.
