(* BSIM7_13169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46124683708521 ops=27581172 p=12 *)
Lemma bsim_13169_00 : halts (TM_from_str "1RB1LC_1LC0RD_0LC1LD_1RE0LA_---0RF_1RG0RC_1RB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27581188). vm_cast_no_check (eq_refl (Some true)). Qed.
