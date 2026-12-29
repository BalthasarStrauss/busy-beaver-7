(* BSIM7_14850.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14850) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22162990418968 ops=21118290 p=12 *)
Lemma bsim_14850_00 : halts (TM_from_str "1RB1RD_1LC0RD_1LE0LD_1LB0RA_1LF0LG_1RB0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21118306). vm_cast_no_check (eq_refl (Some true)). Qed.
