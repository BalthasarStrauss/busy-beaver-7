(* BSIM7_10406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62039824069581 ops=44418960 p=12 *)
Lemma bsim_10406_00 : halts (TM_from_str "1RB0LD_0LC1LA_1LD1LA_1RE0RE_1LF0RD_1LG1LB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44418976). vm_cast_no_check (eq_refl (Some true)). Qed.
