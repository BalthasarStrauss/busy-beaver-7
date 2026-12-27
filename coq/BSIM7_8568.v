(* BSIM7_8568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1172373827495 ops=26450850 p=8 *)
Lemma bsim_8568_00 : halts (TM_from_str "1RB0RE_1LC1RG_1LD1RD_0LF0LE_1RF0LD_1RC0RG_0RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26450866). vm_cast_no_check (eq_refl (Some true)). Qed.
