(* BSIM7_18862.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18862) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301610632985 ops=25172760 p=12 *)
Lemma bsim_18862_00 : halts (TM_from_str "1RB0LG_1LC0RA_0LF0RD_0RA0LE_1LB0LE_1LA0LE_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
