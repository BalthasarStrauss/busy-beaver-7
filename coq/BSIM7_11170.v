(* BSIM7_11170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=16393703141131 ops=45574588 p=12 *)
Lemma bsim_11170_00 : ~ halts (TM_from_str "1RB0RB_1LC1RA_0LF1LD_0RE1LE_1LA0LC_1LG1RA_1RA---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 45574604). vm_cast_no_check (eq_refl (Some false)). Qed.
