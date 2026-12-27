(* BSIM7_4479.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147279523755877 ops=31670283 p=12 *)
Lemma bsim_4479_00 : halts (TM_from_str "1RB---_1LC1RG_1RF1RD_1RF1LE_1LC0LE_1RA0RD_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31670299). vm_cast_no_check (eq_refl (Some true)). Qed.
