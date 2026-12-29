(* BSIM7_15436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2396451989879 ops=26491116 p=12 *)
Lemma bsim_15436_00 : halts (TM_from_str "1RB0RD_1LC0RA_1LD1LC_1RE0LB_0RG0RF_---1RA_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26491132). vm_cast_no_check (eq_refl (Some true)). Qed.
