(* BSIM7_7665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2729958169277001 ops=457959076 p=9 *)
Lemma bsim_7665_00 : halts (TM_from_str "1RB0RF_1LC0LB_0LE1LD_1LC0LD_1LF1LG_1RA0RF_1RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 457959092). vm_cast_no_check (eq_refl (Some true)). Qed.
