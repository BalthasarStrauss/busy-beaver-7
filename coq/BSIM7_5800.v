(* BSIM7_5800.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5800) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106934461224782 ops=29645662 p=10 *)
Lemma bsim_5800_00 : halts (TM_from_str "1RB0LA_0LC1LG_1LF1RD_0RE0RC_1LC0RD_0LA0LB_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29645678). vm_cast_no_check (eq_refl (Some true)). Qed.
