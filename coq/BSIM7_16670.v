(* BSIM7_16670.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16670) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60380024278212 ops=22782381 p=9 *)
Lemma bsim_16670_00 : halts (TM_from_str "1RB0RB_1LC0RA_0LF0RD_1LC1LE_1LC1LG_1LA0LD_1LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22782397). vm_cast_no_check (eq_refl (Some true)). Qed.
