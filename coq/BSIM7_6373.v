(* BSIM7_6373.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6373) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23241221386373 ops=20024027 p=12 *)
Lemma bsim_6373_00 : halts (TM_from_str "1RB1RG_1LC1LD_0LD0LB_0RE0RA_1RC1LF_0LC1RB_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20024043). vm_cast_no_check (eq_refl (Some true)). Qed.
