(* BSIM7_6476.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27007629364 ops=136482480 p=8 *)
Lemma bsim_6476_00 : halts (TM_from_str "1RB0LD_0RC1RC_1LA0RA_1RE0LD_0RF---_0LC0RG_1LC1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 136482496). vm_cast_no_check (eq_refl (Some true)). Qed.
