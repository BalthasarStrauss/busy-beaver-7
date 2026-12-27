(* BSIM7_8854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737656137447 ops=40824846 p=8 *)
Lemma bsim_8854_00 : halts (TM_from_str "1RB0LG_0RC0RC_0RD1RB_1LE1RC_1LF---_1LA0RG_1RC1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40824862). vm_cast_no_check (eq_refl (Some true)). Qed.
