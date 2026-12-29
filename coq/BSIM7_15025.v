(* BSIM7_15025.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15025) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37671614691 ops=21043420 p=12 *)
Lemma bsim_15025_00 : halts (TM_from_str "1RB0RD_0RC0LE_1LC0LD_1RA0RF_0RD1LB_1RG0LA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21043436). vm_cast_no_check (eq_refl (Some true)). Qed.
