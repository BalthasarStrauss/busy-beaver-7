(* BSIM7_16609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12594367955770 ops=22385801 p=12 *)
Lemma bsim_16609_00 : halts (TM_from_str "1RB1RD_1LC1LB_0LF0RD_0RB0RE_0LD0RC_1RG0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22385817). vm_cast_no_check (eq_refl (Some true)). Qed.
