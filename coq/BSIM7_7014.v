(* BSIM7_7014.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7014) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49616688796634 ops=31507129 p=12 *)
Lemma bsim_7014_00 : halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_1LE0LD_1RC0RF_0RG0LC_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31507145). vm_cast_no_check (eq_refl (Some true)). Qed.
