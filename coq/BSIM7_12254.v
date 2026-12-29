(* BSIM7_12254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36751334196565 ops=21465791 p=12 *)
Lemma bsim_12254_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1RA_1RE0LG_1RF0RD_1RC0RC_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21465807). vm_cast_no_check (eq_refl (Some true)). Qed.
