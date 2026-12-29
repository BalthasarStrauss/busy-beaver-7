(* BSIM7_3210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37400920867 ops=26889271 p=6 *)
Lemma bsim_3210_00 : halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RA_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26889287). vm_cast_no_check (eq_refl (Some true)). Qed.
