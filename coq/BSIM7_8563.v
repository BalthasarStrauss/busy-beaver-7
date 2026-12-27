(* BSIM7_8563.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8563) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13862340211435 ops=25679390 p=12 *)
Lemma bsim_8563_00 : halts (TM_from_str "1RB1RD_1LC0RD_0LG1LA_1RA0LE_0LF1LB_0RB0RF_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25679406). vm_cast_no_check (eq_refl (Some true)). Qed.
