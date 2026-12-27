(* BSIM7_2406.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74992131469 ops=33226091 p=6 *)
Lemma bsim_2406_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LD1RA_1LA0LD_1RF1RE_0LC0RG_0RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33226107). vm_cast_no_check (eq_refl (Some true)). Qed.
