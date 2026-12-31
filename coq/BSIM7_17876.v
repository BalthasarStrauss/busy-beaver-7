(* BSIM7_17876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49178248156 ops=25059732 p=6 *)
Lemma bsim_17876_00 : halts (TM_from_str "1RB0RG_0LC0RC_---0LD_1LE1RG_0RF0LE_1LD1RA_1RD0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 25059748). vm_cast_no_check (eq_refl (Some true)). Qed.
