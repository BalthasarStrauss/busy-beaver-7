(* BSIM7_14315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17218943950809 ops=20725038 p=4 *)
Lemma bsim_14315_00 : halts (TM_from_str "1RB0RF_1LC1RA_1RD1LD_1RE0LC_---0LB_1RE0RG_1RA0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 20725054). vm_cast_no_check (eq_refl (Some true)). Qed.
