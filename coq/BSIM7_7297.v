(* BSIM7_7297.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7297) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63149281926 ops=31002279 p=12 *)
Lemma bsim_7297_00 : halts (TM_from_str "1RB0RF_1RC1RC_0RD1LE_0LE1RA_1LC1LD_1RG1RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31002295). vm_cast_no_check (eq_refl (Some true)). Qed.
