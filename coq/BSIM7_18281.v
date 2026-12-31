(* BSIM7_18281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18116229131457 ops=22086862 p=12 *)
Lemma bsim_18281_00 : halts (TM_from_str "1RB0RE_1RC1RG_1LD1LE_1RA0LE_1RF0LC_1RA1LA_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086878). vm_cast_no_check (eq_refl (Some true)). Qed.
