(* BSIM7_9974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33021545021 ops=43622447 p=4 *)
Lemma bsim_9974_00 : halts (TM_from_str "1RB1RC_1LC0LG_0LD0LB_1RE1LF_0RA0RE_1RG---_0RA0RD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 43622463). vm_cast_no_check (eq_refl (Some true)). Qed.
