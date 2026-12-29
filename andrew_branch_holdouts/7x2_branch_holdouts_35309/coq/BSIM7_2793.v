(* BSIM7_2793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26288113723 ops=23996355 p=12 *)
Lemma bsim_2793_00 : halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LE1RB_1RF1LD_1RG---_1LF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.
