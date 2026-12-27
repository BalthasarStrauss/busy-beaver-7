(* BSIM7_6054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52284185017167 ops=37320591 p=12 *)
Lemma bsim_6054_00 : halts (TM_from_str "1RB0RA_1LC0RA_1LD0LB_1RB1LE_1LF0RF_0LD0LG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37320607). vm_cast_no_check (eq_refl (Some true)). Qed.
