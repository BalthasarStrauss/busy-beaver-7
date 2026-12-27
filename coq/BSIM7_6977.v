(* BSIM7_6977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=196120392464600 ops=26433200 p=9 *)
Lemma bsim_6977_00 : halts (TM_from_str "1RB0RA_1RC0LD_1LB0RA_1RG0LE_1RF---_1LF0LG_0LC0RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 26433216). vm_cast_no_check (eq_refl (Some true)). Qed.
