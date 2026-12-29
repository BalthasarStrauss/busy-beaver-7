(* BSIM7_13084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126215255393767 ops=35800725 p=10 *)
Lemma bsim_13084_00 : halts (TM_from_str "1RB0LE_1RC0RC_1LD1RB_1RE1LD_1RA1LF_1LG0LA_---0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35800741). vm_cast_no_check (eq_refl (Some true)). Qed.
