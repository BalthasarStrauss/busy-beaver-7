(* BSIM7_6031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6031) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=617422675728 ops=37100347 p=5 *)
Lemma bsim_6031_00 : halts (TM_from_str "1RB1RE_0LC0RF_1RG1LD_0RA1LG_1LB0RA_---1RC_1RA0LG") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 37100363). vm_cast_no_check (eq_refl (Some true)). Qed.
