(* BSIM7_1740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222275790869218 ops=25687524 p=12 *)
Lemma bsim_1740_00 : halts (TM_from_str "1RB0RG_0RC0RF_0LD1LA_1LE0LB_0RB0LC_1RA---_1RD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25687540). vm_cast_no_check (eq_refl (Some true)). Qed.
