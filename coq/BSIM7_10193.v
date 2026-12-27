(* BSIM7_10193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75945669452779 ops=41707325 p=4 *)
Lemma bsim_10193_00 : halts (TM_from_str "1RB1LD_1LC0RF_0LE0RA_1LC1LG_1LA0LB_1RB0RF_1LE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 41707341). vm_cast_no_check (eq_refl (Some true)). Qed.
