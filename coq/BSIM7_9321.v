(* BSIM7_9321.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9321) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56509871871385 ops=41764798 p=12 *)
Lemma bsim_9321_00 : halts (TM_from_str "1RB1LF_1LC1RE_0LD0RD_1LA1LB_0RB0RE_0RF0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41764814). vm_cast_no_check (eq_refl (Some true)). Qed.
