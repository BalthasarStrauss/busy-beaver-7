(* BSIM7_12081.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12081) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15305734779603 ops=20725038 p=4 *)
Lemma bsim_12081_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RD1LD_1RE0LC_1RA0LB_1RG0RE_---1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 20725054). vm_cast_no_check (eq_refl (Some true)). Qed.
