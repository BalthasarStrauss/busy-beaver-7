(* BSIM7_5845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53911988427696 ops=35311223 p=12 *)
Lemma bsim_5845_00 : halts (TM_from_str "1RB1LF_1RC1RA_1LD0RA_---1LE_1LG0RC_0LB1RG_1LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35311239). vm_cast_no_check (eq_refl (Some true)). Qed.
