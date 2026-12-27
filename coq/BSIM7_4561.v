(* BSIM7_4561.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4561) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17590768400308 ops=25840820 p=12 *)
Lemma bsim_4561_00 : halts (TM_from_str "1RB0LF_1RC0RD_1RD0RE_1LE1RA_0LG0RF_0LA1LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25840836). vm_cast_no_check (eq_refl (Some true)). Qed.
