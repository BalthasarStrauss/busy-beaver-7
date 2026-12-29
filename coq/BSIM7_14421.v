(* BSIM7_14421.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14421) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203498155154 ops=21255587 p=9 *)
Lemma bsim_14421_00 : halts (TM_from_str "1RB0LC_1RC1LD_1LB1RG_0RA1RE_0RF0LF_0RB1LD_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21255603). vm_cast_no_check (eq_refl (Some true)). Qed.
