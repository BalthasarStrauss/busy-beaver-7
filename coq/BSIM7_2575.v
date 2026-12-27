(* BSIM7_2575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52776765786504 ops=26217114 p=12 *)
Lemma bsim_2575_00 : halts (TM_from_str "1RB0RG_1RC0RF_1LD0LG_0LE1LD_0RA1LA_1RA1RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26217130). vm_cast_no_check (eq_refl (Some true)). Qed.
