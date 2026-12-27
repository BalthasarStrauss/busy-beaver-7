(* BSIM7_3084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22766206463343 ops=36915334 p=6 *)
Lemma bsim_3084_00 : halts (TM_from_str "1RB0RE_1RC0RG_1LD0RA_1RF0LE_1LD1LE_---1RG_1RB0RD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36915350). vm_cast_no_check (eq_refl (Some true)). Qed.
