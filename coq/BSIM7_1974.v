(* BSIM7_1974.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1974) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7398740540924 ops=28554748 p=12 *)
Lemma bsim_1974_00 : halts (TM_from_str "1RB0LB_1LC0LA_0RD0LB_1RE1RD_0RF0RD_1LB0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28554764). vm_cast_no_check (eq_refl (Some true)). Qed.
