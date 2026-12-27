(* BSIM7_3073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88313243347837 ops=36747372 p=12 *)
Lemma bsim_3073_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LE0LD_1LB1RC_1RB1LG_1RC0RA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36747388). vm_cast_no_check (eq_refl (Some true)). Qed.
