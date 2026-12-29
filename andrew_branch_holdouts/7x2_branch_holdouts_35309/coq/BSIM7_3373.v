(* BSIM7_3373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15007166051638 ops=30075130 p=12 *)
Lemma bsim_3373_00 : halts (TM_from_str "1RB1RA_1LC0RA_1LD0LD_1RC1LE_0LF0LC_1RA0RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30075146). vm_cast_no_check (eq_refl (Some true)). Qed.
