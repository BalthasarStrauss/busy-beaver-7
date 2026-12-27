(* BSIM7_8347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131312457222016 ops=39170062 p=12 *)
Lemma bsim_8347_00 : halts (TM_from_str "1RB0RF_1LC0LF_1RD0LB_0RE0RE_1RA1RB_1RC0RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39170078). vm_cast_no_check (eq_refl (Some true)). Qed.
