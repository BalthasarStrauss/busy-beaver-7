(* BSIM7_18854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59137936700943 ops=25168177 p=12 *)
Lemma bsim_18854_00 : halts (TM_from_str "1RB---_0LC1RD_0LG0LD_1RE0LF_1RF0RA_1LC0RC_0RD1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25168193). vm_cast_no_check (eq_refl (Some true)). Qed.
