(* BSIM7_13171.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13171) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=306633701360 ops=27737166 p=8 *)
Lemma bsim_13171_00 : halts (TM_from_str "1RB---_0RC0RG_0RD0LF_1LC1RE_1RD1RA_1LG0LF_1RE1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27737182). vm_cast_no_check (eq_refl (Some true)). Qed.
