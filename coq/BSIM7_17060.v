(* BSIM7_17060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100830013238083 ops=20980983 p=12 *)
Lemma bsim_17060_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LF1LD_0LE1LA_0RA0LC_1LD1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20980999). vm_cast_no_check (eq_refl (Some true)). Qed.
