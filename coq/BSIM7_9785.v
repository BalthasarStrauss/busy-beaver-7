(* BSIM7_9785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47717211357160 ops=42870310 p=12 *)
Lemma bsim_9785_00 : halts (TM_from_str "1RB0LE_0RC0RG_1LD1RB_0LE1RA_1LG1LF_0LD0LC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42870326). vm_cast_no_check (eq_refl (Some true)). Qed.
