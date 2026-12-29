(* BSIM7_4135.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4135) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302653068819 ops=44626429 p=12 *)
Lemma bsim_4135_00 : halts (TM_from_str "1RB0LG_1LC1RF_0RD0LC_0LB1LE_0LF1LB_0RA0RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44626445). vm_cast_no_check (eq_refl (Some true)). Qed.
