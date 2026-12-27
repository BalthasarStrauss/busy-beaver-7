(* BSIM7_9903.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157649485504792 ops=43281248 p=10 *)
Lemma bsim_9903_00 : halts (TM_from_str "1RB1LB_1LC0LB_1RD0LB_0RA1RE_0RF0RG_0RC0LF_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 43281264). vm_cast_no_check (eq_refl (Some true)). Qed.
