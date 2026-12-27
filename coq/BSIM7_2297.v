(* BSIM7_2297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=81761005301 ops=32033980 p=6 *)
Lemma bsim_2297_00 : ~ halts (TM_from_str "1RB0LF_1LC0RE_1LG1LD_1RB1LB_0RB1RA_1LA1LF_0RD---") c0.
Proof. apply (accel_nonhalts _ 6 (N.to_nat 200000) 32033996). vm_cast_no_check (eq_refl (Some false)). Qed.
