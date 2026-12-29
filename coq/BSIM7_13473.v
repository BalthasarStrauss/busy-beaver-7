(* BSIM7_13473.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13473) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553099493048 ops=20322167 p=10 *)
Lemma bsim_13473_00 : halts (TM_from_str "1RB0RB_1LC1RC_1LE1RD_---1LE_1RF0LB_1RG0RG_0RA0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
