(* BSIM7_2632.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2632) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28007144348 ops=18289827 p=12 *)
Lemma bsim_2632_00 : halts (TM_from_str "1RB1LE_1RC0RA_1LD1RD_0RF1LE_0LA0LB_1LF0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18289843). vm_cast_no_check (eq_refl (Some true)). Qed.
