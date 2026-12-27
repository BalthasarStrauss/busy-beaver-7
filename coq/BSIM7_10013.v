(* BSIM7_10013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101572000757765 ops=43740786 p=12 *)
Lemma bsim_10013_00 : halts (TM_from_str "1RB1RF_1LC0RF_0LB0RD_1RF1LE_0LD0LE_1RA0LG_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.
