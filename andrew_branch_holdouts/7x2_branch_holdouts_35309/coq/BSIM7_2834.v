(* BSIM7_2834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53094870022 ops=24569307 p=12 *)
Lemma bsim_2834_00 : halts (TM_from_str "1RB0LC_1RC1RA_1LD1LA_1RF1LE_1RG1LD_1RE0RD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24569323). vm_cast_no_check (eq_refl (Some true)). Qed.
