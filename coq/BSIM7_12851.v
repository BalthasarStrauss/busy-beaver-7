(* BSIM7_12851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114935791651923 ops=30283751 p=12 *)
Lemma bsim_12851_00 : halts (TM_from_str "1RB1LG_1LC0RB_0LE1LD_1RB0RF_0RA0LD_1LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30283767). vm_cast_no_check (eq_refl (Some true)). Qed.
