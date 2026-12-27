(* BSIM7_8632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51082380508153 ops=34796345 p=12 *)
Lemma bsim_8632_00 : halts (TM_from_str "1RB1LF_0LC0RB_0RA1LD_1LE---_1LC0LG_0LG0LB_1LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34796361). vm_cast_no_check (eq_refl (Some true)). Qed.
