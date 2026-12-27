(* BSIM7_5471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36432991939023 ops=34694659 p=12 *)
Lemma bsim_5471_00 : halts (TM_from_str "1RB1LG_0LC0RA_1LD1RC_0LE1LB_1LF0RB_1LA0LC_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34694675). vm_cast_no_check (eq_refl (Some true)). Qed.
