(* BSIM7_12261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19510355132783 ops=22309165 p=12 *)
Lemma bsim_12261_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RF1RE_1RD0RC_1RA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22309181). vm_cast_no_check (eq_refl (Some true)). Qed.
