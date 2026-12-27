(* BSIM7_3396.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3396) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1098607174992 ops=38908314 p=6 *)
Lemma bsim_3396_00 : halts (TM_from_str "1RB1RC_0LC1LF_0RG0RD_0RE1RD_1LA1LB_1LB0LB_1RA---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 38908330). vm_cast_no_check (eq_refl (Some true)). Qed.
