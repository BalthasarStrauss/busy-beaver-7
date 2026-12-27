(* BSIM7_8878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25035629869 ops=40881170 p=8 *)
Lemma bsim_8878_00 : halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_1RC0LB_1RA0RF_1LE1RG_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40881186). vm_cast_no_check (eq_refl (Some true)). Qed.
