(* BSIM7_15053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7330526082891 ops=23899468 p=12 *)
Lemma bsim_15053_00 : halts (TM_from_str "1RB0LG_1LC0RD_1LA0LD_1LB0RE_0RA0RF_1RD0RB_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23899484). vm_cast_no_check (eq_refl (Some true)). Qed.
