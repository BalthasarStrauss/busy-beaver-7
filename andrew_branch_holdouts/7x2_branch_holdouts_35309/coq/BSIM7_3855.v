(* BSIM7_3855.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3855) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49722170823180 ops=34759068 p=12 *)
Lemma bsim_3855_00 : halts (TM_from_str "1RB1LE_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34759084). vm_cast_no_check (eq_refl (Some true)). Qed.
