(* BSIM7_2227.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2227) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63854396777614 ops=31345368 p=6 *)
Lemma bsim_2227_00 : halts (TM_from_str "1RB0LC_0RC1RF_1RD0RC_1RE0RA_0LF0LE_1RB1RG_1LE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31345384). vm_cast_no_check (eq_refl (Some true)). Qed.
