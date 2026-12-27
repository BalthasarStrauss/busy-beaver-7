(* BSIM7_2217.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2217) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43525713855738 ops=31240389 p=10 *)
Lemma bsim_2217_00 : halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_1LE1RF_1LC0LE_0RA1RE_1RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31240405). vm_cast_no_check (eq_refl (Some true)). Qed.
