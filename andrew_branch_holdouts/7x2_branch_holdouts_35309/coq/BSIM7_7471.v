(* BSIM7_7471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2423371444296 ops=355626490 p=6 *)
Lemma bsim_7471_00 : halts (TM_from_str "1RB0RC_1RC1RF_0LD0LC_1RE1LC_0RF1LD_1RA1RG_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 355626506). vm_cast_no_check (eq_refl (Some true)). Qed.
