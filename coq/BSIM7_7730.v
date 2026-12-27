(* BSIM7_7730.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7730) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145556587455 ops=29158968 p=12 *)
Lemma bsim_7730_00 : halts (TM_from_str "1RB0RF_1RC0LE_0RD0LF_1RE0RA_1LB0LE_1RG0RA_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29158984). vm_cast_no_check (eq_refl (Some true)). Qed.
