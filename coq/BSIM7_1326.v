(* BSIM7_1326.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1326) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98568440255 ops=20384444 p=9 *)
Lemma bsim_1326_00 : halts (TM_from_str "1RB0RG_1RC1RD_0RD1RA_1LE1RB_0LF0LA_0LA1LE_0LE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20384460). vm_cast_no_check (eq_refl (Some true)). Qed.
