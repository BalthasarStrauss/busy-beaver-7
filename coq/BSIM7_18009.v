(* BSIM7_18009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132079118719861 ops=20147017 p=12 *)
Lemma bsim_18009_00 : halts (TM_from_str "1RB0RF_1LC0LG_0LG0LD_1RE1LA_1RA0LG_1RD0LB_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147033). vm_cast_no_check (eq_refl (Some true)). Qed.
