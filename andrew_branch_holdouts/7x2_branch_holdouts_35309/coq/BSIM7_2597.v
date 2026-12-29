(* BSIM7_2597.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2597) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22247054579 ops=18069900 p=12 *)
Lemma bsim_2597_00 : halts (TM_from_str "1RB---_1RC1RB_1LD1LE_1RA0LC_1LF0RG_1LA1LE_0LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 18069916). vm_cast_no_check (eq_refl (Some true)). Qed.
