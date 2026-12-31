(* BSIM7_18162.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18162) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3640797779667 ops=21241425 p=6 *)
Lemma bsim_18162_00 : halts (TM_from_str "1RB0RF_0RC0RB_1LD0RA_0LE0LB_1RE0LC_0RG---_0RG0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21241441). vm_cast_no_check (eq_refl (Some true)). Qed.
