(* BSIM7_8771.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56747611307803 ops=40496489 p=8 *)
Lemma bsim_8771_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC0RF_1RE0RA_---0LA_0RF0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
