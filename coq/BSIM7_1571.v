(* BSIM7_1571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46268284257 ops=24571646 p=7 *)
Lemma bsim_1571_00 : halts (TM_from_str "1RB0RA_0LC1LF_0RE1LD_0LE1LE_1RA0LG_1LA1LB_0LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24571662). vm_cast_no_check (eq_refl (Some true)). Qed.
