(* BSIM7_1556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=815123663 ops=2982578 p=11 *)
Lemma bsim_1556_00 : ~ halts (TM_from_str "1RB0RE_1LC1RB_0LF0LD_1RE1LD_1RA0RB_0LG1LB_---1RF") c0.
Proof. apply (accel_nonhalts _ 11 (N.to_nat 200000) 2982594). vm_cast_no_check (eq_refl (Some false)). Qed.
