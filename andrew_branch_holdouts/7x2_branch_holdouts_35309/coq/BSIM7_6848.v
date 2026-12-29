(* BSIM7_6848.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6848) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19766213149 ops=221015068 p=12 *)
Lemma bsim_6848_00 : halts (TM_from_str "1RB---_0LC0LA_1LE0RD_1LB0RF_1LF1LD_1RC1LG_1LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 221015084). vm_cast_no_check (eq_refl (Some true)). Qed.
