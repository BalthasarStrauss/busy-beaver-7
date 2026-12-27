(* BSIM7_2238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130132839441872 ops=31431120 p=10 *)
Lemma bsim_2238_00 : halts (TM_from_str "1RB1LD_0LC0RF_1RA0LD_1LE1LB_1RA1LG_1LE0RF_---1LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.
