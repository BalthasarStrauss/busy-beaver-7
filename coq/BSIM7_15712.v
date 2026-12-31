(* BSIM7_15712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31200737373722 ops=27194301 p=12 *)
Lemma bsim_15712_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC0LG_0LF1LG_1LA0RD_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27194317). vm_cast_no_check (eq_refl (Some true)). Qed.
