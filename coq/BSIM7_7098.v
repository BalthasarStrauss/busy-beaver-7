(* BSIM7_7098.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7098) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572701487901 ops=22086644 p=12 *)
Lemma bsim_7098_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD1RE_0LF0LE_1RA1LD_1RD1RC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
