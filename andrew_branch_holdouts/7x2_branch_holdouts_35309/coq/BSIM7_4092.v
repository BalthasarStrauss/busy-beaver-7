(* BSIM7_4092.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4092) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102302708468068 ops=43472282 p=12 *)
Lemma bsim_4092_00 : halts (TM_from_str "1RB1LG_0LC0RB_0RA1RD_0LE1RA_1LA0RF_1LC---_0LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43472298). vm_cast_no_check (eq_refl (Some true)). Qed.
