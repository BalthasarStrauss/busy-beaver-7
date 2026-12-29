(* BSIM7_12949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4792549842619 ops=20499523 p=12 *)
Lemma bsim_12949_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RB1LD_1LE0LB_1LC1LD_0LE1RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20499539). vm_cast_no_check (eq_refl (Some true)). Qed.
