(* BSIM7_10933.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10933) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=262147972803168 ops=46147001 p=12 *)
Lemma bsim_10933_00 : halts (TM_from_str "1RB0RA_1LC0RF_1LF1LD_0LE---_1RC0RB_1RA1LG_0LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46147017). vm_cast_no_check (eq_refl (Some true)). Qed.
