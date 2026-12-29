(* BSIM7_11825.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11825) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28395768489138 ops=27688012 p=12 *)
Lemma bsim_11825_00 : halts (TM_from_str "1RB1LC_0LB0RC_1RD0LC_0LA1RE_1RF---_0RG0RA_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27688028). vm_cast_no_check (eq_refl (Some true)). Qed.
