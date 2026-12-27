(* BSIM7_3372.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3372) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61528678118897 ops=38598764 p=12 *)
Lemma bsim_3372_00 : halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_0RE0RD_1RA1RC_1LG1LD_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38598780). vm_cast_no_check (eq_refl (Some true)). Qed.
