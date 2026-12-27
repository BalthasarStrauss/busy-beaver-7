(* BSIM7_6952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26947245355831 ops=23100780 p=12 *)
Lemma bsim_6952_00 : halts (TM_from_str "1RB0RA_1LC0LC_0LD0RD_1RA1LE_1LF0LG_0LD1LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23100796). vm_cast_no_check (eq_refl (Some true)). Qed.
