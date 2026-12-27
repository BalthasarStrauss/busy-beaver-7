(* BSIM7_3200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12573207470118 ops=24224623 p=4 *)
Lemma bsim_3200_00 : halts (TM_from_str "1RB0RC_0LC1LC_1RD1LB_1RA0RE_0RB1LF_0RF0LG_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 24224639). vm_cast_no_check (eq_refl (Some true)). Qed.
