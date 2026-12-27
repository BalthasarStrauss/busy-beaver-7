(* BSIM7_10575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632999 ops=25172760 p=12 *)
Lemma bsim_10575_00 : halts (TM_from_str "1RB1LG_1LC0RA_0LF0RD_0LF0LE_1LB1RD_1LA0LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
