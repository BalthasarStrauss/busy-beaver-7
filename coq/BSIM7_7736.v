(* BSIM7_7736.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7736) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2865835780581 ops=29369557 p=12 *)
Lemma bsim_7736_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LD0LB_1LE1LB_1LF0LG_1RA1RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29369573). vm_cast_no_check (eq_refl (Some true)). Qed.
