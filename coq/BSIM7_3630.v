(* BSIM7_3630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66720178408238 ops=39891708 p=12 *)
Lemma bsim_3630_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LF0RE_0RD1LA_0LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39891724). vm_cast_no_check (eq_refl (Some true)). Qed.
