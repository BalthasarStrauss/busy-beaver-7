(* BSIM7_4313.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101380471537534 ops=25206742 p=12 *)
Lemma bsim_4313_00 : halts (TM_from_str "1RB1RF_0RC1RA_1LD0LF_1LE---_1RB0LE_0RE0LG_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25206758). vm_cast_no_check (eq_refl (Some true)). Qed.
