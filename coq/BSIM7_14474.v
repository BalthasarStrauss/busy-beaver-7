(* BSIM7_14474.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14474) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301557134089 ops=25172760 p=12 *)
Lemma bsim_14474_00 : halts (TM_from_str "1RB0RF_1LC0RA_0LE0RD_1LB0LD_1LF0LD_1RB0LG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25172776). vm_cast_no_check (eq_refl (Some true)). Qed.
