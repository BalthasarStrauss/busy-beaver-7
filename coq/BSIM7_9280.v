(* BSIM7_9280.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9280) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89578428842988 ops=41608937 p=8 *)
Lemma bsim_9280_00 : halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RD_0RF0LA_0RD1RG_1RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41608953). vm_cast_no_check (eq_refl (Some true)). Qed.
