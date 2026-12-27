(* BSIM7_2767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6649581183197 ops=32768276 p=4 *)
Lemma bsim_2767_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE0LG_0RE0LB_0RB1LB_0RE---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 32768292). vm_cast_no_check (eq_refl (Some true)). Qed.
