(* BSIM7_16703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131854421976668 ops=22836885 p=12 *)
Lemma bsim_16703_00 : halts (TM_from_str "1RB0LG_1RC0RC_1LD0RC_0LB1LE_0LF1LA_0RB0LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22836901). vm_cast_no_check (eq_refl (Some true)). Qed.
