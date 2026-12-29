(* BSIM7_13606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6952890632614 ops=20136631 p=8 *)
Lemma bsim_13606_00 : halts (TM_from_str "1RB0RE_1LC0RA_1RD0LC_1RE---_0RF0LC_1LB0RG_1LA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20136647). vm_cast_no_check (eq_refl (Some true)). Qed.
