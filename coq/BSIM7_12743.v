(* BSIM7_12743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91291815323090 ops=35976744 p=12 *)
Lemma bsim_12743_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LE0LD_1RE0RA_1LF1LC_0LG0LE_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35976760). vm_cast_no_check (eq_refl (Some true)). Qed.
