(* BSIM7_10968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572166019837 ops=46401232 p=12 *)
Lemma bsim_10968_00 : halts (TM_from_str "1RB0RB_0RC1LF_1RD---_1RE1RG_1LA0RC_0LB0LF_1RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401248). vm_cast_no_check (eq_refl (Some true)). Qed.
