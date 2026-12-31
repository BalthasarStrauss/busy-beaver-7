(* BSIM7_16579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25347236495 ops=22311134 p=10 *)
Lemma bsim_16579_00 : halts (TM_from_str "1RB0LC_1RC0LD_0LB0RF_1RA1LE_1LC1LB_1RA0RG_0LB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22311150). vm_cast_no_check (eq_refl (Some true)). Qed.
