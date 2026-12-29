(* BSIM7_11542.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11542) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16313111616912 ops=28647068 p=12 *)
Lemma bsim_11542_00 : halts (TM_from_str "1RB0RG_1LC0RE_1RB0LD_0LE1LF_1RA1LB_0LE---_0RG0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28647084). vm_cast_no_check (eq_refl (Some true)). Qed.
