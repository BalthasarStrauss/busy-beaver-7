(* BSIM7_5139.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5139) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125780768902 ops=79789527 p=12 *)
Lemma bsim_5139_00 : halts (TM_from_str "1RB1LG_1LC1RB_---1LD_1RD0LE_0LF1LE_0RG0RA_1RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79789543). vm_cast_no_check (eq_refl (Some true)). Qed.
