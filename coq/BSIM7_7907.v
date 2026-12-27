(* BSIM7_7907.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7907) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1288188110642 ops=33737640 p=8 *)
Lemma bsim_7907_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RF1LD_1RE0LB_---0LD_1RG0RF_0RA0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33737656). vm_cast_no_check (eq_refl (Some true)). Qed.
