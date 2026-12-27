(* BSIM7_3524.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56007663760 ops=28029840 p=10 *)
Lemma bsim_3524_00 : halts (TM_from_str "1RB---_1LC0RD_1RG0LD_1RE0LE_0LF0RA_1LB1LC_1RD0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28029856). vm_cast_no_check (eq_refl (Some true)). Qed.
