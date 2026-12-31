(* BSIM7_17160.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17160) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59655578610390 ops=23842136 p=10 *)
Lemma bsim_17160_00 : halts (TM_from_str "1RB---_1LC0RG_1RF0LD_1LE1RB_0LB1LA_0RD0RF_1LB0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23842152). vm_cast_no_check (eq_refl (Some true)). Qed.
