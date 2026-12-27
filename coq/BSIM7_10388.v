(* BSIM7_10388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175921927564222 ops=44335276 p=12 *)
Lemma bsim_10388_00 : halts (TM_from_str "1RB0RA_1RC1RF_1LD1RA_1LB1LE_0LG0LD_1LC0LD_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44335292). vm_cast_no_check (eq_refl (Some true)). Qed.
