(* BSIM7_6553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7397743055356 ops=29158393 p=12 *)
Lemma bsim_6553_00 : halts (TM_from_str "1RB0RF_0LC---_0LE0LD_1LC1LD_1RF1LB_1RA0RG_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158409). vm_cast_no_check (eq_refl (Some true)). Qed.
