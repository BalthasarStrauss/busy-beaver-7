(* BSIM7_8227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58916816244 ops=38523034 p=12 *)
Lemma bsim_8227_00 : halts (TM_from_str "1RB0RF_1RC0LG_1LD1RB_1RA1LE_1RC1LC_---1RA_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38523050). vm_cast_no_check (eq_refl (Some true)). Qed.
