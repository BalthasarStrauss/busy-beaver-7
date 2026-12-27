(* BSIM7_9988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571963198236 ops=43740786 p=12 *)
Lemma bsim_9988_00 : halts (TM_from_str "1RB0LC_1LA0RG_1RD1LF_1RE0LB_1RB1RD_0LC0LF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
