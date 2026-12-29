(* BSIM7_13843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18102132548573 ops=22538469 p=12 *)
Lemma bsim_13843_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_1LA0LD_0RF1RF_1RA0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22538485). vm_cast_no_check (eq_refl (Some true)). Qed.
