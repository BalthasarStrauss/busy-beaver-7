(* BSIM7_3132.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36143023341 ops=26166416 p=12 *)
Lemma bsim_3132_00 : halts (TM_from_str "1RB1LA_1RC1RE_1LD---_1RG1LA_1RB0LF_0RD1LE_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
