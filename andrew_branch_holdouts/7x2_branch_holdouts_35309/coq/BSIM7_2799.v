(* BSIM7_2799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26288113681 ops=23996355 p=12 *)
Lemma bsim_2799_00 : halts (TM_from_str "1RB1LE_1LC0RA_1RD1LB_1RG0RE_0LF1RB_1RC1LE_------") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.
