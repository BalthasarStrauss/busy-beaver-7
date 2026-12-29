(* BSIM7_13056.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13056) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57177324513454 ops=32604606 p=10 *)
Lemma bsim_13056_00 : halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB1LD_---0RF_0RG0LG_1RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32604622). vm_cast_no_check (eq_refl (Some true)). Qed.
