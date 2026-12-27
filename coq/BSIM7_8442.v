(* BSIM7_8442.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8442) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83393012918003 ops=39780692 p=12 *)
Lemma bsim_8442_00 : halts (TM_from_str "1RB0LB_1LC0RC_1RE0LD_1LB1LF_0RE1RA_0LG---_0LB1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39780708). vm_cast_no_check (eq_refl (Some true)). Qed.
