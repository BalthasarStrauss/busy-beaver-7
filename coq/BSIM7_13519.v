(* BSIM7_13519.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13519) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219608719166 ops=24526580 p=8 *)
Lemma bsim_13519_00 : halts (TM_from_str "1RB0LE_1RC0RD_1RD0RG_1RE0RA_1LF0RA_0LA0LE_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24526596). vm_cast_no_check (eq_refl (Some true)). Qed.
