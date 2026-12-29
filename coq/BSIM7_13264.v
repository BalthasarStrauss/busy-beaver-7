(* BSIM7_13264.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169292383897 ops=40154128 p=12 *)
Lemma bsim_13264_00 : halts (TM_from_str "1RB1LF_1LC1RD_1LA0LB_0RE0RC_0LF1RD_0LG---_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40154144). vm_cast_no_check (eq_refl (Some true)). Qed.
