(* BSIM7_7750.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7750) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33057145122968 ops=29684431 p=10 *)
Lemma bsim_7750_00 : halts (TM_from_str "1RB0LB_1LC0RG_1RE1LD_0LC1LF_0LF---_1LD1LA_1RB1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29684447). vm_cast_no_check (eq_refl (Some true)). Qed.
