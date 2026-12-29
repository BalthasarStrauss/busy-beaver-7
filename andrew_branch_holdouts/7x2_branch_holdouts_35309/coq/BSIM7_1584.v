(* BSIM7_1584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118654592070 ops=3196256 p=12 *)
Lemma bsim_1584_00 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB1LB_0RB0LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3196272). vm_cast_no_check (eq_refl (Some true)). Qed.
