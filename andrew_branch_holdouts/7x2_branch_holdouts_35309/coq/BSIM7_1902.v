(* BSIM7_1902.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1902) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3574325273759 ops=7417655 p=9 *)
Lemma bsim_1902_00 : halts (TM_from_str "1RB---_0LC1RG_1LF0RD_1RE0RF_1RC1LD_0LG0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 7417671). vm_cast_no_check (eq_refl (Some true)). Qed.
