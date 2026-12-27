(* BSIM7_10225.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10225) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75778311345448 ops=43814422 p=12 *)
Lemma bsim_10225_00 : halts (TM_from_str "1RB1RE_0LC1LB_1RE1LD_1LB0LF_0RA0RE_0LG---_0LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43814438). vm_cast_no_check (eq_refl (Some true)). Qed.
