(* BSIM7_14312.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39214064721102 ops=20245899 p=12 *)
Lemma bsim_14312_00 : halts (TM_from_str "1RB1RA_1LC0RB_1LG0LD_0RE1LD_0LF0LB_0LB---_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20245915). vm_cast_no_check (eq_refl (Some true)). Qed.
