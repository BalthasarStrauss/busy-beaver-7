(* BSIM7_3150.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3150) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=795306753125 ops=37833237 p=6 *)
Lemma bsim_3150_00 : halts (TM_from_str "1RB0LE_1RC0LD_1LB0RE_1RA0LC_1RF0LG_0LF1RB_1LA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37833253). vm_cast_no_check (eq_refl (Some true)). Qed.
