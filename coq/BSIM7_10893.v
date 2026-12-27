(* BSIM7_10893.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10893) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74561368512773 ops=45920502 p=11 *)
Lemma bsim_10893_00 : halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE1LA_1RC0LB_1RC0RG_---1RC") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 45920518). vm_cast_no_check (eq_refl (Some true)). Qed.
