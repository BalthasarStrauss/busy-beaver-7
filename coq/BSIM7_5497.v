(* BSIM7_5497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50741156393398 ops=35113340 p=12 *)
Lemma bsim_5497_00 : halts (TM_from_str "1RB0RA_0LC0LE_1LD1LC_1LE0LG_0LF0RF_1RA1LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35113356). vm_cast_no_check (eq_refl (Some true)). Qed.
