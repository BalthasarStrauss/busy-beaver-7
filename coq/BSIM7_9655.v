(* BSIM7_9655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=729851750481 ops=29658469 p=9 *)
Lemma bsim_9655_00 : halts (TM_from_str "1RB1RF_1LC0RA_0RE0LD_1LE0LC_1RA0LC_0LC0RG_0RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29658485). vm_cast_no_check (eq_refl (Some true)). Qed.
