(* BSIM7_1959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3653098060468 ops=28271712 p=6 *)
Lemma bsim_1959_00 : halts (TM_from_str "1RB0RF_1RC1RA_1RD---_1LE1LD_1LA0LD_1RE0RG_1LA0RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28271728). vm_cast_no_check (eq_refl (Some true)). Qed.
