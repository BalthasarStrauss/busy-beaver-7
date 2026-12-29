(* BSIM7_7029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25526860874 ops=245852033 p=12 *)
Lemma bsim_7029_00 : halts (TM_from_str "1RB0RF_1LC0LE_1RD0LD_1LB0LB_1RE0RA_1RG0RC_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 245852049). vm_cast_no_check (eq_refl (Some true)). Qed.
