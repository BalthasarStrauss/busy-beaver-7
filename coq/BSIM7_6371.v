(* BSIM7_6371.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6371) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27184223896953 ops=38094699 p=12 *)
Lemma bsim_6371_00 : halts (TM_from_str "1RB0RG_0RC0RE_0LD0RA_1LE1LE_1RF1LE_---1RA_1RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38094715). vm_cast_no_check (eq_refl (Some true)). Qed.
