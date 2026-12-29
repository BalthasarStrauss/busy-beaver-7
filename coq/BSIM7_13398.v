(* BSIM7_13398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1026512771355 ops=31430800 p=4 *)
Lemma bsim_13398_00 : halts (TM_from_str "1RB0RA_1LC0RC_0LD0LB_0RE1RD_1RA0LF_1LE1LG_1LB---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 31430816). vm_cast_no_check (eq_refl (Some true)). Qed.
