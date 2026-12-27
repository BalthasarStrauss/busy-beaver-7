(* BSIM7_8876.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8876) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25035496659 ops=40881170 p=8 *)
Lemma bsim_8876_00 : halts (TM_from_str "1RB0RA_0LC0RE_1LD1RC_0RE0LB_1RA0RF_1LG0RG_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40881186). vm_cast_no_check (eq_refl (Some true)). Qed.
